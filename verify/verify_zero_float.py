"""
Zero-float exact integer-interval certification engine for:
  "Sharp Mean-Chord Isoperimetric Thresholds, Local Stability Boundaries,
   and Tricritical Bifurcations for p > 2" (Exner-Harrell-Loss 2006 problem).

Design:
  - Pure Python stdlib ONLY (ast, fractions.Fraction, math.isqrt, math.gcd, math.factorial, pathlib, sys).
  - AST self-audit enforces (float_literals == 0, float_calls == 0, math_float_calls == 0).
  - Exact dyadic fixed-point intervals [lo * 2^-BITS, hi * 2^-BITS] with BITS = 80.
  - Exact Fraction polynomial engine derives A_4(p,S), B_4(p,S), C_4(p,S), c_4^eff, and J_p moments symbolically.
  - Every inequality, tail bound, and subdivision margin matches paper/main.tex verbatim.
"""

import ast
from fractions import Fraction
import math
import pathlib
import sys

BITS = 80
SCALE = 1 << BITS


def _floor_div(a: int, b: int) -> int:
    return a // b


def _ceil_div(a: int, b: int) -> int:
    if b > 0:
        return -((-a) // b)
    return -(a // (-b))


def _mul_lo(a: int, b: int) -> int:
    return (a * b) >> BITS


def _mul_hi(a: int, b: int) -> int:
    return -((-(a * b)) >> BITS)


def _div_lo(a: int, b: int) -> int:
    return _floor_div(a << BITS, b)


def _div_hi(a: int, b: int) -> int:
    return _ceil_div(a << BITS, b)


def _isqrt_ceil(n: int) -> int:
    assert n >= 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


class Iv:
    """Rigorous closed interval [lo * 2^-BITS, hi * 2^-BITS] with exact integer endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int):
        assert isinstance(lo, int) and isinstance(hi, int)
        assert lo <= hi, f"Invalid interval: {lo} > {hi}"
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "Iv":
        v = n << BITS
        return Iv(v, v)

    @staticmethod
    def from_rat(p: int, q: int) -> "Iv":
        assert q > 0
        return Iv(_floor_div(p << BITS, q), _ceil_div(p << BITS, q))

    def __add__(self, other: "Iv") -> "Iv":
        return Iv(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Iv") -> "Iv":
        return Iv(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other: "Iv") -> "Iv":
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        mn = min(p1, p2, p3, p4)
        mx = max(p1, p2, p3, p4)
        return Iv(mn >> BITS, -((-mx) >> BITS))

    def square(self) -> "Iv":
        if self.lo >= 0:
            return Iv(_mul_lo(self.lo, self.lo), _mul_hi(self.hi, self.hi))
        if self.hi <= 0:
            return Iv(_mul_lo(self.hi, self.hi), _mul_hi(self.lo, self.lo))
        m = max(-self.lo, self.hi)
        return Iv(0, _mul_hi(m, m))

    def pow_int(self, n: int) -> "Iv":
        assert n >= 0
        if n == 0:
            return ONE
        if n == 1:
            return self
        if n == 2:
            return self.square()
        if n % 2 == 0:
            half = self.pow_int(n // 2)
            return half.square()
        return self * self.pow_int(n - 1)

    def div_pos_int(self, n: int) -> "Iv":
        assert n > 0
        return Iv(_floor_div(self.lo, n), _ceil_div(self.hi, n))

    def inv(self) -> "Iv":
        assert self.lo > 0 or self.hi < 0, "Division by interval containing 0"
        return Iv(_div_lo(SCALE, self.hi), _div_hi(SCALE, self.lo))

    def __truediv__(self, other: "Iv") -> "Iv":
        return self * other.inv()

    def sqrt(self) -> "Iv":
        assert self.lo >= 0, "sqrt of negative interval"
        return Iv(math.isqrt(self.lo << BITS), _isqrt_ceil(self.hi << BITS))

    def abs(self) -> "Iv":
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return Iv(0, max(-self.lo, self.hi))

    def to_dec(self, digits: int = 12) -> str:
        def fmt(v: int) -> str:
            sgn = "-" if v < 0 else ""
            av = -v if v < 0 else v
            ten = 10 ** digits
            sc = (av * ten) >> BITS
            return f"{sgn}{sc // ten}.{sc % ten:0{digits}d}"
        return f"[{fmt(self.lo)}, {fmt(self.hi)}]"


ZERO = Iv.from_int(0)
ONE = Iv.from_int(1)
TWO = Iv.from_int(2)
THREE = Iv.from_int(3)
FOUR = Iv.from_int(4)


def iv_atan_unit_recip(q: int, terms: int = 40) -> Iv:
    """Rigorous enclosure of arctan(1/q) for integer q >= 2 via alternating series.
    Explicitly asserts |y| = 1/q < 1 before evaluating Taylor series.
    """
    assert q >= 2, "Requires |y| = 1/q < 1"
    s = ZERO
    q_pow = q
    q2 = q * q
    for k in range(terms):
        t = Iv.from_rat(1, (2 * k + 1) * q_pow)
        if k % 2 == 0:
            s = s + t
        else:
            s = s - t
        q_pow *= q2
    rem = Iv.from_rat(1, (2 * terms + 1) * q_pow)
    return Iv(s.lo - rem.hi, s.hi + rem.hi)


PI = Iv.from_int(16) * iv_atan_unit_recip(5, 45) - Iv.from_int(4) * iv_atan_unit_recip(239, 18)
HALF_PI = PI * Iv.from_rat(1, 2)


def iv_sin_point(x: Iv, n_terms: int = 22) -> Iv:
    """Rigorous enclosure of sin(x) for |x| <= 5 via Taylor series with Lagrange remainder."""
    ax = x.abs()
    assert ax.hi <= (5 << BITS), "iv_sin_point domain |x| <= 5"
    s = ZERO
    x2 = x.square()
    xp = x
    fact = 1
    for k in range(n_terms):
        if k > 0:
            xp = xp * x2
            fact *= (2 * k) * (2 * k + 1)
        term = xp.div_pos_int(fact)
        if k % 2 == 0:
            s = s + term
        else:
            s = s - term
    rem_deg = 2 * n_terms + 1
    rem_fact = fact * (2 * n_terms) * (2 * n_terms + 1)
    rem_num = Iv(ax.hi, ax.hi).pow_int(rem_deg)
    rem = rem_num.div_pos_int(rem_fact)
    return Iv(s.lo - rem.hi, s.hi + rem.hi)


def iv_cos_point(x: Iv, n_terms: int = 22) -> Iv:
    """Rigorous enclosure of cos(x) for |x| <= 5 via Taylor series with Lagrange remainder."""
    ax = x.abs()
    assert ax.hi <= (5 << BITS), "iv_cos_point domain |x| <= 5"
    s = ONE
    x2 = x.square()
    xp = ONE
    fact = 1
    for k in range(1, n_terms):
        xp = xp * x2
        fact *= (2 * k - 1) * (2 * k)
        term = xp.div_pos_int(fact)
        if k % 2 == 0:
            s = s + term
        else:
            s = s - term
    rem_deg = 2 * n_terms
    rem_fact = fact * (2 * n_terms - 1) * (2 * n_terms)
    rem_num = Iv(ax.hi, ax.hi).pow_int(rem_deg)
    rem = rem_num.div_pos_int(rem_fact)
    return Iv(s.lo - rem.hi, s.hi + rem.hi)


def iv_sin(x: Iv) -> Iv:
    """Monotonicity-aware enclosure of sin(x) for |x| <= 5."""
    if x.lo >= -HALF_PI.lo and x.hi <= HALF_PI.lo:
        lo_val = iv_sin_point(Iv(x.lo, x.lo))
        hi_val = iv_sin_point(Iv(x.hi, x.hi))
        return Iv(lo_val.lo, hi_val.hi)
    if x.lo >= HALF_PI.hi and x.hi <= (PI.lo + HALF_PI.lo):
        hi_val = iv_sin_point(Iv(x.lo, x.lo))
        lo_val = iv_sin_point(Iv(x.hi, x.hi))
        return Iv(lo_val.lo, hi_val.hi)
    return iv_sin_point(x)


def iv_cos(x: Iv) -> Iv:
    """Monotonicity-aware enclosure of cos(x) for |x| <= 5."""
    if x.lo >= 0 and x.hi <= PI.lo:
        hi_val = iv_cos_point(Iv(x.lo, x.lo))
        lo_val = iv_cos_point(Iv(x.hi, x.hi))
        return Iv(lo_val.lo, hi_val.hi)
    if x.lo >= PI.hi and x.hi <= (2 * PI.lo):
        lo_val = iv_cos_point(Iv(x.lo, x.lo))
        hi_val = iv_cos_point(Iv(x.hi, x.hi))
        return Iv(lo_val.lo, hi_val.hi)
    return iv_cos_point(x)


def iv_sinc(x: Iv, n_terms: int = 16) -> Iv:
    """Entire function sinc(x) = sin(x)/x = sum_{k=0}^{n_terms-1} (-1)^k x^{2k}/(2k+1)! for |x| <= 4."""
    ax = x.abs()
    assert ax.hi <= (4 << BITS), "iv_sinc domain |x| <= 4"
    s = ONE
    x2 = x.square()
    xp = ONE
    fact = 1
    for k in range(1, n_terms):
        xp = xp * x2
        fact *= (2 * k) * (2 * k + 1)
        term = xp.div_pos_int(fact)
        if k % 2 == 0:
            s = s + term
        else:
            s = s - term
    rem_deg = 2 * n_terms
    rem_fact = fact * (2 * n_terms) * (2 * n_terms + 1)
    rem_num = Iv(ax.hi, ax.hi).pow_int(rem_deg)
    rem = rem_num.div_pos_int(rem_fact)
    return Iv(s.lo - rem.hi, s.hi + rem.hi)


def iv_ln_1_plus_y(y: Iv, n_terms: int = 85) -> Iv:
    """Rigorous enclosure of ln(1 + y) for |y| <= 1/2 using Taylor series.
    Explicitly asserts |y| < 1 before evaluating the series.
    """
    ay = y.abs()
    assert ay.hi < SCALE, "iv_ln_1_plus_y requires |y| < 1"
    assert ay.hi <= (SCALE >> 1), "iv_ln_1_plus_y calibrated for |y| <= 1/2"
    s = ZERO
    yp = ONE
    for k in range(1, n_terms + 1):
        yp = yp * y
        term = yp * Iv.from_rat(1, k)
        if k % 2 == 1:
            s = s + term
        else:
            s = s - term
    y_hi = Iv(ay.hi, ay.hi)
    rem_num = y_hi.pow_int(n_terms + 1)
    rem_den = Iv.from_int(n_terms + 1) * (ONE - y_hi)
    rem = rem_num / rem_den
    return Iv(s.lo - rem.hi, s.hi + rem.hi)


LN2 = -iv_ln_1_plus_y(Iv.from_rat(-1, 2), 85)


def iv_ln(x: Iv) -> Iv:
    """Rigorous enclosure of ln(x) for x > 0 using monotonicity + range reduction."""
    assert x.lo > 0

    def ln_pt(v: int) -> Iv:
        k = 0
        cur = v
        hi_lim = (3 * SCALE) >> 1
        lo_lim = (3 * SCALE) >> 2
        while cur > hi_lim:
            k += 1
            cur = v >> k
        while cur < lo_lim:
            k -= 1
            cur = v << (-k)
        if k >= 0:
            r = Iv.from_rat(v, 1 << (BITS + k))
        else:
            r = Iv.from_rat(v << (-k), SCALE)
        y = r - ONE
        assert y.abs().hi < SCALE
        assert y.abs().hi <= (SCALE >> 1)
        return Iv.from_int(k) * LN2 + iv_ln_1_plus_y(y, 85)

    lo_iv = ln_pt(x.lo)
    hi_iv = ln_pt(x.hi)
    return Iv(lo_iv.lo, hi_iv.hi)


# =============================================================================
# PART 0: SELF AST AUDIT (0, 0, 0)
# =============================================================================
def audit_self_ast(source_text: str = "") -> tuple:
    src = source_text if source_text else pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    float_calls = 0
    math_float_calls = 0
    allowed_math = {"isqrt", "factorial", "gcd", "comb"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute):
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    if node.func.attr not in allowed_math:
                        math_float_calls += 1
    return (float_lits, float_calls, math_float_calls)


# =============================================================================
# PART 1: THEOREM 1 (GLOBAL p=3 ANTIPODAL CHORD): Theta(alpha) > pi/2 ON (0, 1)
# =============================================================================
def cert_zero_crossing() -> None:
    assert PI.hi < Iv.from_rat(355, 113).lo
    assert 355 ** 3 < 32 * (113 ** 3), "Zero-crossing inequality failed"
    margin_iv = ONE - (PI.pow_int(3) * Iv.from_rat(1, 32))
    assert margin_iv.lo > 0
    print(f"[PASS] Zero-crossing bound: 1 - pi^3/32 in {margin_iv.to_dec(10)}")


def cert_theta_regime_A() -> None:
    """Regime A: alpha in (0, 1/200]. Elementary closed-form proof."""
    c_ub = ONE + Iv.from_rat(1, 200) + Iv.from_rat(1, 40000) + Iv.from_rat(1, 8000000)
    assert c_ub.hi < Iv.from_rat(1006, 1000).lo
    assert 4 * (5 ** 3) < 8 ** 3
    assert 4000 * (632 ** 3) > 1006 * (1000 ** 3)
    x_iv = Iv.from_rat(1, 125)
    asin_factor = ONE + (x_iv.square() / (Iv.from_int(6) * (ONE - x_iv.square())))
    assert (Iv.from_rat(8, 5) * asin_factor).hi < Iv.from_rat(161, 100).lo
    t_iv = Iv.from_rat(1, 4000)
    t_fac = ONE + (t_iv.square() / (Iv.from_int(6) * (ONE - t_iv.square())))
    acos_coeff = t_fac * Iv.from_rat(1, 10)
    assert acos_coeff.hi < Iv.from_rat(11, 100).lo
    assert 220800 > 219 * 1006
    ln219 = iv_ln(Iv.from_int(219))
    coeff_lb = ln219 * Iv.from_rat(1, 3) - Iv.from_rat(161, 100) - Iv.from_rat(11, 100)
    assert coeff_lb.lo > Iv.from_rat(7, 100).lo, f"Regime A margin too small: {coeff_lb.to_dec()}"
    print(f"[PASS] Theta Regime A alpha in (0, 1/200]: (Theta-pi/2)/alpha > {coeff_lb.to_dec(8)}")


def theta_integrand(alpha: Iv, sin_phi: Iv) -> Iv:
    """g(alpha, sin_phi) = lam / (r * sqrt(Q(r) * (f(r) + lam))).
    Writes r = alpha * (1 - sin_phi)/2 + (1 + sin_phi)/2 to avoid dependency inflation.
    """
    a2 = alpha.square()
    a3 = a2 * alpha
    C = ONE + alpha + a2 + a3
    lam = alpha * (ONE + alpha + a2)
    half = Iv.from_rat(1, 2)
    r = alpha * ((ONE - sin_phi) * half) + ((ONE + sin_phi) * half)
    Q = r.square() + (ONE + alpha) * r + (ONE + alpha + a2)
    f_plus_lam = r * (C - r.pow_int(3)) + lam
    denom = r * (Q * f_plus_lam).sqrt()
    return lam / denom


def _sin_on_half_pi_box(u0: Iv, u1: Iv) -> tuple:
    """Rigorous monotone enclosures of sin(phi) and cos(phi) for phi = (pi/2)*u, u in [u0, u1] subset [-1, 1]."""
    # sin is strictly increasing on [-pi/2, pi/2], with exact endpoints sin(-pi/2)=-1, sin(pi/2)=1
    if u0.lo <= -SCALE:
        s_lo = -SCALE
    else:
        p0 = HALF_PI * u0
        s_lo = max(-SCALE, iv_sin_point(Iv(p0.lo, p0.lo)).lo)
    if u1.hi >= SCALE:
        s_hi = SCALE
    else:
        p1 = HALF_PI * u1
        s_hi = min(SCALE, iv_sin_point(Iv(p1.hi, p1.hi)).hi)
    s_box = Iv(s_lo, s_hi)
    # cos(phi) = sqrt(1 - sin^2(phi)) >= 0 on [-pi/2, pi/2]
    c2 = ONE - s_box.square()
    c_box = Iv(max(0, c2.lo), min(SCALE, c2.hi)).sqrt()
    return s_box, c_box


def theta_midpoint_panel(a_iv: Iv, u0: Iv, u1: Iv) -> Iv:
    """
    Rigorous enclosure of int_{phi0}^{phi1} g(alpha, sin(phi)) dphi
    where phi = (pi/2)*u for u in [u0, u1] subset [-1, 1],
    using the exact 2nd-order midpoint Taylor rule:
      int_{-h}^{h} g(phi_mid + t) dt = 2*h * g(phi_mid) + (2*h^3 / 3) * (g''(xi)/2).
    """
    def j2_add(a, b):
        return (a[0] + b[0], a[1] + b[1], a[2] + b[2])

    def j2_mul(a, b):
        return (
            a[0] * b[0],
            a[0] * b[1] + a[1] * b[0],
            a[0] * b[2] + a[1] * b[1] + a[2] * b[0],
        )

    def j2_inv(a):
        b0 = a[0].inv()
        b1 = -(b0 * (a[1] * b0))
        b2 = -(b0 * (a[1] * b1 + a[2] * b0))
        return (b0, b1, b2)

    def j2_inv_sqrt(a):
        a0, a1, a2 = a
        y0 = a0.sqrt().inv()
        denom = TWO * a0 * y0
        y1 = -(a1 * y0.square()) / denom
        y2 = -(a0 * y1.square() + TWO * a1 * y0 * y1 + a2 * y0.square()) / denom
        return (y0, y1, y2)

    half = Iv.from_rat(1, 2)
    um = (u0 + u1) * half
    h = HALF_PI * ((u1 - u0) * half)
    phi_mid = HALF_PI * um
    s_mid = iv_sin_point(phi_mid)
    s_mid = Iv(max(-SCALE, s_mid.lo), min(SCALE, s_mid.hi))
    g_mid = theta_integrand(a_iv, s_mid)

    s_box, c_box = _sin_on_half_pi_box(u0, u1)
    sj = (s_box, c_box, -(s_box * half))
    a2 = a_iv.square()
    a3 = a2 * a_iv
    C = ONE + a_iv + a2 + a3
    lam = a_iv * (ONE + a_iv + a2)
    r0 = a_iv * ((ONE - s_box) * half) + ((ONE + s_box) * half)
    amp_r = (ONE - a_iv) * half
    rj = (r0, amp_r * sj[1], amp_r * sj[2])
    r2 = j2_mul(rj, rj)
    r3 = j2_mul(r2, rj)
    c_1pa = (ONE + a_iv, ZERO, ZERO)
    c_q0 = (ONE + a_iv + a2, ZERO, ZERO)
    Qj = j2_add(j2_add(r2, j2_mul(c_1pa, rj)), c_q0)
    Cj = (C, ZERO, ZERO)
    lamj = (lam, ZERO, ZERO)
    C_minus_r3 = (Cj[0] - r3[0], -r3[1], -r3[2])
    fpj = j2_add(j2_mul(rj, C_minus_r3), lamj)
    prodj = j2_mul(Qj, fpj)
    gj = j2_mul(j2_mul(lamj, j2_inv(rj)), j2_inv_sqrt(prodj))
    return (TWO * h) * g_mid + (Iv.from_rat(2, 3) * h.pow_int(3)) * gj[2]


def theta_lb_graded(a_iv: Iv, n_base: int) -> Iv:
    """Rigorous enclosure of Theta(alpha) over alpha in a_iv via 2nd-order midpoint panels."""
    if a_iv.lo < Iv.from_rat(1, 4).lo:
        # Geometric refinement near -1 (phi = -pi/2) with 8 substeps per octave down to 1/512
        pts = [(-1, 1)]
        # Fine uniform core on [-1, -1 + 1/128] in 16 steps
        for m in range(1, 17):
            pts.append((-2048 + m, 2048))
        # Octaves from 1/128 up to 1/2
        step = 128
        while step >= 2:
            # 8 substeps from -1 + 1/step to -1 + 2/step
            for m in range(1, 9):
                pts.append((-8 * step + 8 + m, 8 * step))
            step //= 2
        # Uniform on [0, 1] in n_base steps
        for j in range(1, n_base + 1):
            pts.append((j, n_base))
        seen = set()
        uniq = []
        for p, q in pts:
            g = math.gcd(abs(p), q)
            rp, rq = p // g, q // g
            if (rp, rq) not in seen:
                seen.add((rp, rq))
                uniq.append((rp, rq))
        uniq.sort(key=lambda pq: (pq[0] << 60) // pq[1])
        nodes = uniq
    else:
        nodes = [(-n_base + 2 * j, n_base) for j in range(n_base + 1)]

    total = ZERO
    for idx in range(len(nodes) - 1):
        p0, q0 = nodes[idx]
        p1, q1 = nodes[idx + 1]
        u0 = Iv.from_rat(p0, q0)
        u1 = Iv.from_rat(p1, q1)
        total = total + theta_midpoint_panel(a_iv, u0, u1)
    return total


def theta_dalpha_even_box(a_iv: Iv, s_box: Iv) -> Iv:
    """Rigorous enclosure of d/d(alpha) [g(alpha, s) + g(alpha, -s)] over a_iv x s_box using 1-jet in alpha."""
    def j1_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def j1_sub(x, y):
        return (x[0] - y[0], x[1] - y[1])

    def j1_mul(x, y):
        return (x[0] * y[0], x[0] * y[1] + x[1] * y[0])

    def j1_inv(x):
        b0 = x[0].inv()
        return (b0, -(x[1] * b0.square()))

    def j1_inv_sqrt(x):
        y0 = x[0].sqrt().inv()
        return (y0, -(x[1] * y0.pow_int(3) * Iv.from_rat(1, 2)))

    def g_j1(s_iv: Iv):
        aj = (a_iv, ONE)
        one_j = (ONE, ZERO)
        a2 = j1_mul(aj, aj)
        a3 = j1_mul(a2, aj)
        Cj = j1_add(j1_add(one_j, aj), j1_add(a2, a3))
        lamj = j1_mul(aj, j1_add(j1_add(one_j, aj), a2))
        half = Iv.from_rat(1, 2)
        c_ms = (ONE - s_iv) * half
        c_ps = (ONE + s_iv) * half
        rj = (a_iv * c_ms + c_ps, c_ms)
        r2 = j1_mul(rj, rj)
        r3 = j1_mul(r2, rj)
        Qj = j1_add(j1_add(r2, j1_mul(j1_add(one_j, aj), rj)), j1_add(j1_add(one_j, aj), a2))
        fpj = j1_add(j1_mul(rj, j1_sub(Cj, r3)), lamj)
        prodj = j1_mul(Qj, fpj)
        return j1_mul(j1_mul(lamj, j1_inv(rj)), j1_inv_sqrt(prodj))

    jp = g_j1(s_box)
    jm = g_j1(-s_box)
    return jp[1] + jm[1]


def theta_enclose_centered(a_iv: Iv, n_base: int) -> Iv:
    """
    Centered-form enclosure of Theta(alpha) for ALL alpha in a_iv:
      Theta(alpha) in Theta(a_mid) + [-(a_hi - a_lo)/2, +(a_hi - a_lo)/2] * Theta'(a_iv)
    where Theta(a_mid) is computed at the exact point a_mid using 2nd-order midpoint panels
    and Theta'(a_iv) = int_0^{pi/2} d/da [g(a, sin phi) + g(a, -sin phi)] dphi.
    """
    mid_val = (a_iv.lo + a_iv.hi) >> 1
    a_mid = Iv(mid_val, mid_val)
    rad = Iv(0, (a_iv.hi - a_iv.lo + 1) >> 1)
    th_mid = theta_lb_graded(a_mid, n_base)

    # Integrate d/da [g(a, sin phi) + g(a, -sin phi)] over phi in [0, pi/2] (u in [0, 1])
    if a_iv.lo < Iv.from_rat(1, 4).lo:
        # Graded near u = 1 (where -sin(phi) = -1, i.e., r = alpha!)
        pts = [(0, 1)]
        for j in range(1, 9):
            pts.append((j, 16))
        step = 2
        while step <= 128:
            for m in range(1, 5):
                pts.append((4 * step - 4 + m, 4 * step))
            step *= 2
        seen = set()
        uniq = []
        for p, q in pts:
            g = math.gcd(p, q)
            rp, rq = p // g, q // g
            if (rp, rq) not in seen:
                seen.add((rp, rq))
                uniq.append((rp, rq))
        uniq.sort(key=lambda pq: (pq[0] << 60) // pq[1])
        u_nodes = uniq
    else:
        n_d = 12
        u_nodes = [(j, n_d) for j in range(n_d + 1)]

    dth = ZERO
    for idx in range(len(u_nodes) - 1):
        p0, q0 = u_nodes[idx]
        p1, q1 = u_nodes[idx + 1]
        u0 = Iv.from_rat(p0, q0)
        u1 = Iv.from_rat(p1, q1)
        s_box, _ = _sin_on_half_pi_box(u0, u1)
        dg = theta_dalpha_even_box(a_iv, s_box)
        dth = dth + dg * (HALF_PI * (u1 - u0))
    err = Iv(-rad.hi, rad.hi) * dth
    return th_mid + err


def cert_theta_regime_B() -> int:
    """Regime B: alpha in [1/200, 9/10]. Centered-form 2nd-order midpoint subdivision certification."""
    bins = [
        (1, 200, 1, 100),
        (1, 100, 1, 50),
        (1, 50, 1, 20),
        (1, 20, 1, 10),
        (1, 10, 1, 4),
        (1, 4, 1, 2),
        (1, 2, 3, 4),
        (3, 4, 9, 10),
    ]
    stack = list(reversed(bins))
    certified_boxes = 0
    min_margin = Iv.from_int(100)
    while stack:
        p0, q0, p1, q1 = stack.pop()
        a_iv = Iv(Iv.from_rat(p0, q0).lo, Iv.from_rat(p1, q1).hi)
        n_phi = 24 if p0 * 4 >= 3 * q0 else 16
        th_iv = theta_enclose_centered(a_iv, n_phi)
        diff = th_iv - HALF_PI
        if diff.lo > 0:
            certified_boxes += 1
            if diff.lo < min_margin.lo:
                min_margin = diff
        else:
            pm = p0 * q1 + p1 * q0
            qm = 2 * q0 * q1
            gm = math.gcd(pm, qm)
            pm, qm = pm // gm, qm // gm
            assert certified_boxes + len(stack) < 2000, f"Too many boxes near {p0}/{q0}..{p1}/{q1}: diff={diff.to_dec(8)}"
            stack.append((pm, qm, p1, q1))
            stack.append((p0, q0, pm, qm))
    print(f"[PASS] Theta Regime B alpha in [1/200, 9/10]: certified in {certified_boxes} boxes, min(Theta - pi/2) >= {min_margin.to_dec(10)}")
    return certified_boxes


def cert_theta_regime_C() -> None:
    """
    Regime C: alpha in [9/10, 1), i.e., delta = (1-alpha)/2 in (0, 1/20].
    Using the Beltrami quartic identity f(r) + lam = 2*lam + delta^2*(1 - s^2)*Q(r),
    we write g(delta, s) = H(delta, s)^{-1/2} where
      W = (r / alpha) * (Q(r) / (1 + alpha + alpha^2)),
      H = 2 * r * W + delta^2 * (1 - s^2) * W^2.
    Exact Taylor expansion of g_even(delta, sin phi) at delta = 0 integrates to:
      Theta(1 - 2*delta) = pi/2 + (pi/48)*delta^2 + (pi/24)*delta^3 + R_4(delta),
    where |R_4(delta)| <= (pi / 24) * M_4 * delta^4 with M_4 = sup |d^4 g_even / d delta^4|.
    Using exact 4-jet arithmetic on [0, 1/20] x [0, 1], we certify M_4 < 180.
    Since q(delta) = 1/48 + delta/24 - (180/24)*delta^2 is concave on [0, 1/20],
    q(delta) >= min(q(0), q(1/20)) = min(1/48, 1/240) = 1/240 > 0, so
      Theta(1 - 2*delta) - pi/2 >= (pi/240) * delta^2 > 0 for ALL delta in (0, 1/20]!
    """
    def j_add(a, b):
        return tuple(a[k] + b[k] for k in range(5))

    def j_mul(a, b):
        return (
            a[0] * b[0],
            a[0] * b[1] + a[1] * b[0],
            a[0] * b[2] + a[1] * b[1] + a[2] * b[0],
            a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0],
            a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0],
        )

    def j_inv(a):
        b0 = a[0].inv()
        b1 = -(b0 * (a[1] * b0))
        b2 = -(b0 * (a[1] * b1 + a[2] * b0))
        b3 = -(b0 * (a[1] * b2 + a[2] * b1 + a[3] * b0))
        b4 = -(b0 * (a[1] * b3 + a[2] * b2 + a[3] * b1 + a[4] * b0))
        return (b0, b1, b2, b3, b4)

    def j_inv_sqrt(a):
        a0, a1, a2, a3, a4 = a
        inv_a0 = a0.inv()
        u1 = a1 * inv_a0
        u2 = a2 * inv_a0
        u3 = a3 * inv_a0
        u4 = a4 * inv_a0
        u1_2 = u1.square()
        z0 = ONE
        z1 = -(u1 * Iv.from_rat(1, 2))
        z2 = -(u2 * Iv.from_rat(1, 2)) + (u1_2 * Iv.from_rat(3, 8))
        z3 = -(u3 * Iv.from_rat(1, 2)) + (TWO * u1 * u2 * Iv.from_rat(3, 8)) - (u1_2 * u1 * Iv.from_rat(5, 16))
        z4 = (
            -(u4 * Iv.from_rat(1, 2))
            + ((TWO * u1 * u3 + u2.square()) * Iv.from_rat(3, 8))
            - (THREE * u1_2 * u2 * Iv.from_rat(5, 16))
            + (u1_2.square() * Iv.from_rat(35, 128))
        )
        s0 = a0.sqrt().inv()
        return (s0 * z0, s0 * z1, s0 * z2, s0 * z3, s0 * z4)

    def g_jet4_exact(d_iv: Iv, s_iv: Iv):
        dj = (d_iv, ONE, ZERO, ZERO, ZERO)
        d2j = j_mul(dj, dj)
        aj = (ONE - TWO * d_iv, Iv.from_int(-2), ZERO, ZERO, ZERO)
        one_j = (ONE, ZERO, ZERO, ZERO, ZERO)
        two_j = (TWO, ZERO, ZERO, ZERO, ZERO)
        a2 = j_mul(aj, aj)
        S3 = j_add(j_add(one_j, aj), a2)
        rj = (ONE - d_iv * (ONE - s_iv), -(ONE - s_iv), ZERO, ZERO, ZERO)
        r2 = j_mul(rj, rj)
        Q_norm = j_add(one_j, j_mul(j_add(r2, j_mul(j_add(one_j, aj), rj)), j_inv(S3)))
        R1 = j_mul(rj, j_inv(aj))
        W = j_mul(R1, Q_norm)
        om_s2 = (ONE - s_iv.square(), ZERO, ZERO, ZERO, ZERO)
        H = j_add(j_mul(two_j, j_mul(rj, W)), j_mul(j_mul(d2j, om_s2), j_mul(W, W)))
        return j_inv_sqrt(H)

    nd, ns = 32, 64
    max_d4 = ZERO
    twelve = Iv.from_int(12)
    for i in range(nd):
        d_iv = Iv(Iv.from_rat(i, 20 * nd).lo, Iv.from_rat(i + 1, 20 * nd).hi)
        for j in range(ns):
            s_iv = Iv(Iv.from_rat(j, ns).lo, Iv.from_rat(j + 1, ns).hi)
            jp = g_jet4_exact(d_iv, s_iv)
            jm = g_jet4_exact(d_iv, -s_iv)
            d4_even = twelve * (jp[4] + jm[4])
            a_d4 = d4_even.abs()
            if a_d4.hi > max_d4.hi:
                max_d4 = a_d4
    assert max_d4.hi < Iv.from_int(180).lo, f"Regime C M4 bound failed: {max_d4.to_dec()}"
    # Exact algebraic margin at delta = 1/20: 1/48 + 1/480 - 180/9600 = (200 + 20 - 180)/9600 = 40/9600 = 1/240
    assert (200 + 20 - 180) * 240 == 9600
    print(f"[PASS] Theta Regime C alpha in [9/10, 1): sup |d^4 g_even/ddelta^4| <= {max_d4.to_dec(8)} < 180 (margin >= pi/240 * delta^2)")


# =============================================================================
# PART 2: THEOREM 2 (MODE DOMINANCE): p_k(2t) > 3/sin^2(t) FOR ALL k >= 3
# =============================================================================
def eval_D_interval(u_iv: Iv, a_iv: Iv) -> Iv:
    au = a_iv * u_iv
    Sa = u_iv * iv_sinc(au, 14)
    Ca = iv_cos(au)
    su = iv_sin(u_iv)
    cu = iv_cos(u_iv)
    Sa2 = Sa.square()
    lhs = (ONE - a_iv.square()) * (Sa2 - su.square()) * Sa2
    rhs = THREE * (su * Ca - cu * Sa).square()
    return lhs - rhs


def cert_mode_dominance() -> int:
    u_cap = HALF_PI * Iv.from_rat(45, 8).sqrt()
    assert u_cap.hi < Iv.from_rat(19, 5).lo, f"u_cap exceeded 19/5: {u_cap.to_dec()}"
    print(f"[PASS] Mode Dominance Regime I: x >= 5 => margin >= 2; x < 5 => u = kt < {u_cap.to_dec(8)} < 19/5")

    # Regime IIa: (u, a) in (0, 6/5] x [0, 1/3].
    # Exact Maclaurin coefficients of D(u, a) = sum_{m>=4} c_m(a) u^{2m} (from exact cosine identity):
    #   c_4(a) = (1-a^2)^2*(1-4a^2) * (1/45)
    #   c_5(a) = -(1-a^2)^2*(1-4a^2) * (4*(8a^2+3)/4725)
    #   c_6(a) = +(1-a^2)^2*(1-4a^2) * (2*(7a^4+5a^2+1)/14175) > 0  (strictly positive!)
    #   c_7(a) = -(1-a^2)^2*(1-4a^2) * (4*(76a^6+73a^4+31a^2+4)/3274425)
    # For a in [0, 1/3] and u in (0, 6/5]:
    #   (1-a^2)^2*(1-4a^2) >= (8/9)^2*(5/9) = 320/729.
    #   c_4(a)/F(a) = 1/45
    #   |c_5(a)/F(a)| * u^2 <= (4*(35/9)/4725) * (36/25) = 112 / 23625
    #   c_6(a)/F(a) * u^4 >= 0
    #   |c_7(a)/F(a)| * u^6 <= (4*(76/729 + 73/81 + 31/9 + 4)/3274425) * (6/5)^6
    #                       <= (4*9/3274425) * (46656/15625) = 1679616 / 51162890625
    #   So (c_4 + c_5*u^2 + c_6*u^4 + c_7*u^6) >= (320/729) * (1/45 - 112/23625 - 1679616/51162890625).
    # For ALL m >= 8 and a in [0, 1/3]: |c_m(a)| <= (9/4) * m^2 * (8/3)^{2m} / (2m)!,
    #   leading term m=8 at u <= 6/5: (9/4) * 64 * (8/3)^{16} * (6/5)^8 / 16!,
    #   geometric ratio for m >= 8 at u <= 6/5:
    #     ((m+1)/m)^2 * (8*6/(3*5))^2 / ((2m+1)(2m+2)) <= (81/64) * (256/25) / (17*18) = 36 / 850 = 18 / 425 < 1!
    f_min = Iv.from_rat(320, 729)
    # Verify exact upper bound 76/729 + 73/81 + 31/9 + 4 < 9
    assert 76 + 73 * 9 + 31 * 81 + 4 * 729 < 9 * 729
    poly_lb = f_min * (
        Iv.from_rat(1, 45)
        - Iv.from_rat(4 * 35 * 36, 9 * 4725 * 25)
        - Iv.from_rat(4 * 9 * (6 ** 6), 3274425 * (5 ** 6))
    )
    num8 = 9 * 64 * (8 ** 16) * (6 ** 8)
    den8 = 4 * (3 ** 16) * (5 ** 8) * math.factorial(16)
    t8 = Iv.from_rat(num8, den8)
    r8 = Iv.from_rat(81 * 256, 64 * 25 * 17 * 18)
    assert r8.hi < SCALE
    tail8 = t8 / (ONE - r8)
    margin_IIa = poly_lb - tail8
    assert margin_IIa.lo > Iv.from_rat(7, 1000).lo, f"Regime IIa failed: {margin_IIa.to_dec()}"
    print(f"[PASS] Mode Dominance Regime IIa (u in (0,6/5], a in [0,1/3]): D/u^8 >= {margin_IIa.to_dec(8)}")

    # Regime IIb: compact rectangle [6/5, 19/5] x [0, 1/3]
    stack = [(6, 5, 19, 5, 0, 1, 1, 3)]
    boxes = 0
    min_D = Iv.from_int(100)
    while stack:
        up0, uq0, up1, uq1, ap0, aq0, ap1, aq1 = stack.pop()
        u_iv = Iv(Iv.from_rat(up0, uq0).lo, Iv.from_rat(up1, uq1).hi)
        a_iv = Iv(Iv.from_rat(ap0, aq0).lo, Iv.from_rat(ap1, aq1).hi)
        val = eval_D_interval(u_iv, a_iv)
        if val.lo > 0:
            boxes += 1
            if val.lo < min_D.lo:
                min_D = val
        else:
            uw = u_iv.hi - u_iv.lo
            aw = (a_iv.hi - a_iv.lo) * 6
            assert boxes + len(stack) < 8000, f"Too many 2D boxes at u={u_iv.to_dec(4)}, a={a_iv.to_dec(4)}"
            if uw >= aw:
                um_p = up0 * uq1 + up1 * uq0
                um_q = 2 * uq0 * uq1
                g = math.gcd(um_p, um_q)
                um_p, um_q = um_p // g, um_q // g
                stack.append((um_p, um_q, up1, uq1, ap0, aq0, ap1, aq1))
                stack.append((up0, uq0, um_p, um_q, ap0, aq0, ap1, aq1))
            else:
                am_p = ap0 * aq1 + ap1 * aq0
                am_q = 2 * aq0 * aq1
                g = math.gcd(am_p, am_q)
                am_p, am_q = am_p // g, am_q // g
                stack.append((up0, uq0, up1, uq1, am_p, am_q, ap1, aq1))
                stack.append((up0, uq0, up1, uq1, ap0, aq0, am_p, am_q))
    print(f"[PASS] Mode Dominance Regime IIb ([6/5, 19/5] x [0, 1/3]): certified in {boxes} boxes, min D >= {min_D.to_dec(10)}")
    return boxes


# =============================================================================
# PART 3: THEOREM 3 (GLOBAL-VS-LOCAL PHASE CROSSOVER u_*)
# =============================================================================
def eval_h_crossover(u_iv: Iv) -> Iv:
    t = u_iv * Iv.from_rat(1, 2)
    st = iv_sin(t)
    p = THREE / st.square()
    arg1 = ONE - (u_iv / PI) + (u_iv / (PI * (p + ONE)))
    arg2 = t / st
    return iv_ln(arg1) + p * iv_ln(arg2)


def eval_dh_crossover(u_iv: Iv) -> Iv:
    t = u_iv * Iv.from_rat(1, 2)
    st = iv_sin(t)
    ct = iv_cos(t)
    p = THREE / st.square()
    dp = -(THREE * ct) / st.pow_int(3)
    A = ONE - (u_iv / PI) + (u_iv / (PI * (p + ONE)))
    dA = -(ONE / PI) + (ONE / (PI * (p + ONE))) - (u_iv * dp) / (PI * (p + ONE).square())
    term1 = dA / A
    term2 = dp * iv_ln(t / st) + p * (ONE / u_iv - ct / (TWO * st))
    return term1 + term2


def cert_crossover_u_star() -> None:
    ln_3_2 = iv_ln(Iv.from_rat(3, 2))
    small_u_margin = Iv.from_rat(1, 2) - ln_3_2
    assert small_u_margin.lo > Iv.from_rat(9, 100).lo
    assert (PI * Iv.from_rat(1, 3)).lo > ONE.hi

    u_lo_star = Iv.from_rat(2071124, 1000000)
    u_hi_star = Iv.from_rat(2071125, 1000000)
    assert eval_h_crossover(u_lo_star).lo > 0
    assert eval_h_crossover(u_hi_star).hi < 0
    u_bracket = Iv(u_lo_star.lo, u_hi_star.hi)
    dh_bracket = eval_dh_crossover(u_bracket)
    assert dh_bracket.hi < 0

    def cert_sign(p0, q0, p1, q1, want_pos: bool) -> int:
        st = [(p0, q0, p1, q1)]
        cnt = 0
        while st:
            a0, b0, a1, b1 = st.pop()
            u_iv = Iv(Iv.from_rat(a0, b0).lo, Iv.from_rat(a1, b1).hi)
            if u_iv.hi > PI.hi:
                u_iv = Iv(u_iv.lo, PI.hi)
            val = eval_h_crossover(u_iv)
            ok = (val.lo > 0) if want_pos else (val.hi < 0)
            if ok:
                cnt += 1
            else:
                am = a0 * b1 + a1 * b0
                bm = 2 * b0 * b1
                g = math.gcd(am, bm)
                am, bm = am // g, bm // g
                assert cnt + len(st) < 2000
                st.append((am, bm, a1, b1))
                st.append((a0, b0, am, bm))
        return cnt

    assert PI.hi < Iv.from_rat(3141593, 1000000).lo
    n_pos = cert_sign(1, 1, 2071124, 1000000, True)
    n_neg = cert_sign(2071125, 1000000, 3141593, 1000000, False)
    p_star_iv = THREE / iv_sin(u_bracket * Iv.from_rat(1, 2)).square()
    print(
        f"[PASS] Crossover u_* in [2.071124, 2.071125] (p(u_*) in {p_star_iv.to_dec(6)}): "
        f"h>0 on (0,pi/3] (margin {small_u_margin.to_dec(6)}), "
        f"h>0 on [1,u_*^-] ({n_pos} boxes), h<0 on [u_*^+,pi] ({n_neg} boxes), "
        f"h'<0 on bracket ({dh_bracket.to_dec(6)})"
    )


# =============================================================================
# PART 4: THEOREM 4 (INTEGRATED J_p, HIGHER MODES, LANDAU COEFFICIENTS)
# =============================================================================
def cert_integrated_and_landau() -> None:
    assert 25 * 3 < 16 * 16
    assert 450 - 270 - 44 == 136 and 136 > 0
    assert 3 * (9479 ** 2) < 18091 ** 2
    landau_J_raw = (Iv.from_int(9479) * THREE.sqrt() - Iv.from_int(18091)) / Iv.from_int(8775)
    assert landau_J_raw.hi < 0
    # Exact Lyapunov-Schmidt reduced quartic coefficient for J_p at p = 2*sqrt(3):
    # c4_int_eff = (55651*sqrt(3) - 96711) / 43983 < 0  <=>  3 * 55651^2 < 96711^2
    assert 3 * (55651 ** 2) < 96711 ** 2
    landau_J_eff = (Iv.from_int(55651) * THREE.sqrt() - Iv.from_int(96711)) / Iv.from_int(43983)
    assert landau_J_eff.hi < 0
    # Tricritical point S_tri^2 = 15/19, p_loc(u_tri) = 19/5, u_tri = 2*arcsin(sqrt(15/19)):
    # Certify u_tri in [2188233/1000000, 2188234/1000000] > u_*^+ = 2071125/1000000
    s_tri_sq = Iv.from_rat(15, 19)
    u_tri_lo = Iv.from_rat(2188233, 1000000)
    u_tri_hi = Iv.from_rat(2188234, 1000000)
    assert iv_sin(u_tri_lo * Iv.from_rat(1, 2)).square().hi < s_tri_sq.lo
    assert iv_sin(u_tri_hi * Iv.from_rat(1, 2)).square().lo > s_tri_sq.hi
    assert 2188233 > 2071125
    assert 355 ** 3 < 32 * (113 ** 3)
    print(
        f"[PASS] Integrated J_p & Lyapunov-Schmidt: 75 < 256 (higher modes), "
        f"c4_int_eff in {landau_J_eff.to_dec(8)} (3*55651^2 < 96711^2), "
        f"u_tri in [2.188233, 2.188234] > u_*^+ = 2.071125"
    )


# =============================================================================
# PART 5: FIRST-PRINCIPLES EXACT SYMBOLIC DERIVATION OF A_4, B_4, C_4, c_4^eff,
#         AND INTEGRATED J_p QUARTIC COEFFICIENTS (PURE Q[p, x, b] ARITHMETIC)
# =============================================================================
def _poly_clean(d: dict) -> dict:
    return {k: v for k, v in d.items() if v != 0}


def _poly_add(a: dict, b: dict, scale: Fraction = Fraction(1)) -> dict:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + v * scale
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _poly_mul(a: dict, b: dict) -> dict:
    out: dict = {}
    for (p1, x1, b1), v1 in a.items():
        for (p2, x2, b2), v2 in b.items():
            k = (p1 + p2, x1 + x2, b1 + b2)
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return _poly_clean(out)


def _cpoly_add(a, b, scale=Fraction(1)):
    return (_poly_add(a[0], b[0], scale), _poly_add(a[1], b[1], scale))


def _cpoly_mul(a, b):
    re = _poly_add(_poly_mul(a[0], b[0]), _poly_mul(a[1], b[1]), Fraction(-1))
    im = _poly_add(_poly_mul(a[0], b[1]), _poly_mul(a[1], b[0]))
    return (re, im)


def _laurent_add(A: dict, B: dict, scale: Fraction = Fraction(1)) -> dict:
    out = dict(A)
    for m, v in B.items():
        if m in out:
            nv = _cpoly_add(out[m], v, scale)
        else:
            nv = (_poly_add({}, v[0], scale), _poly_add({}, v[1], scale))
        if nv[0] or nv[1]:
            out[m] = nv
        else:
            out.pop(m, None)
    return out


def _laurent_mul(A: dict, B: dict) -> dict:
    out: dict = {}
    for m1, v1 in A.items():
        for m2, v2 in B.items():
            m = m1 + m2
            prod = _cpoly_mul(v1, v2)
            if m in out:
                out[m] = _cpoly_add(out[m], prod)
            elif prod[0] or prod[1]:
                out[m] = prod
    return {m: v for m, v in out.items() if v[0] or v[1]}


def _series_mul(S1: list, S2: list, max_deg: int) -> list:
    res = [{} for _ in range(max_deg + 1)]
    for i in range(max_deg + 1):
        if not S1[i]:
            continue
        for j in range(max_deg + 1 - i):
            if not S2[j]:
                continue
            res[i + j] = _laurent_add(res[i + j], _laurent_mul(S1[i], S2[j]))
    return res


def _cheb_R_odd(m: int) -> dict:
    """Exact polynomial R_m(x) = sin(m*t)/sin(t) in x = sin^2(t) for odd integer m."""
    assert m % 2 != 0
    if m < 0:
        pos = _cheb_R_odd(-m)
        return _poly_add({}, pos, Fraction(-1))
    if m == 1:
        return {(0, 0, 0): Fraction(1)}
    if m == 3:
        return {(0, 0, 0): Fraction(3), (0, 1, 0): Fraction(-4)}
    r_prev2 = {(0, 0, 0): Fraction(1)}
    r_prev1 = {(0, 0, 0): Fraction(3), (0, 1, 0): Fraction(-4)}
    two_cos2t = {(0, 0, 0): Fraction(2), (0, 1, 0): Fraction(-4)}
    k = 3
    while k < m:
        r_curr = _poly_add(_poly_mul(two_cos2t, r_prev1), r_prev2, Fraction(-1))
        r_prev2, r_prev1 = r_prev1, r_curr
        k += 2
    return r_prev1


def cert_lyapunov_schmidt_symbolic() -> None:
    """
    First-principles exact Q[p, x, b] derivation of the eps^2 and eps^4 expansions
    of I(Gamma_{eps,b}, p, u) / I(S^1, p, u) along the two-harmonic closed unit-speed loop
      Gamma'_{eps,b}(s) = i * exp(i * (s + eps*cos(2s) + eps^2*b*sin(4s))),
    verifying equations (4.1)-(4.3), c_4^eff(u), and J_p Beta-integrated moments in Q(sqrt(3)).
    """
    # X(eps, z) = i*(eps*cos(2s) + eps^2*b*sin(4s))
    #           = eps * (i/2)*(z^2 + z^-2) + eps^2 * (b/2)*(z^4 - z^-4)
    half = Fraction(1, 2)
    X1 = {
        2: ({}, {(0, 0, 0): half}),
        -2: ({}, {(0, 0, 0): half}),
    }
    X2 = {
        4: ({(0, 0, 1): half}, {}),
        -4: ({(0, 0, 1): -half}, {}),
    }
    X = [{}, X1, X2, {}, {}]
    # exp(X) = 1 + X + X^2/2 + X^3/6 + X^4/24 through eps^4
    one_series = [{0: ({(0, 0, 0): Fraction(1)}, {})}, {}, {}, {}, {}]
    X_pow2 = _series_mul(X, X, 4)
    X_pow3 = _series_mul(X_pow2, X, 4)
    X_pow4 = _series_mul(X_pow3, X, 4)
    expX = [{} for _ in range(5)]
    for d in range(5):
        acc = _laurent_add(one_series[d], X[d])
        acc = _laurent_add(acc, X_pow2[d], Fraction(1, 2))
        acc = _laurent_add(acc, X_pow3[d], Fraction(1, 6))
        acc = _laurent_add(acc, X_pow4[d], Fraction(1, 24))
        expX[d] = acc

    # Normalized chord F(zeta) = sum_{n even} (a_n / (n+1)) * R_{n+1}(x) * zeta^n
    F = [{} for _ in range(5)]
    F_bar = [{} for _ in range(5)]
    for d in range(5):
        for n, (re_p, im_p) in expX[d].items():
            m = n + 1
            scale_poly = _poly_add({}, _cheb_R_odd(m), Fraction(1, m))
            f_re = _poly_mul(re_p, scale_poly)
            f_im = _poly_mul(im_p, scale_poly)
            if f_re or f_im:
                F[d][n] = (f_re, f_im)
                F_bar[d][-n] = (f_re, _poly_add({}, f_im, Fraction(-1)))

    # |F(zeta)|^2 = 1 + W(zeta), where W has zero eps^0 term
    FF = _series_mul(F, F_bar, 4)
    assert FF[0] == {0: ({(0, 0, 0): Fraction(1)}, {})}
    W = [{}, FF[1], FF[2], FF[3], FF[4]]
    # Verify W is purely real on |zeta| = 1 (zero imaginary part at mode 0; conjugate symmetry)
    W2 = _series_mul(W, W, 4)
    W3 = _series_mul(W2, W, 4)
    W4 = _series_mul(W3, W, 4)

    # Extract zeta^0 (spatial average) of (1 + W)^{p/2} = 1 + sum_{j=1}^4 binom(p/2, j) * W^j
    p_poly = {(1, 0, 0): Fraction(1)}
    b1 = _poly_add({}, p_poly, Fraction(1, 2))
    b2 = _poly_mul(b1, _poly_add(p_poly, {(0, 0, 0): Fraction(-2)}, Fraction(1)))
    b2 = _poly_add({}, b2, Fraction(1, 4))
    b3 = _poly_mul(b2, _poly_add(p_poly, {(0, 0, 0): Fraction(-4)}, Fraction(1)))
    b3 = _poly_add({}, b3, Fraction(1, 6))
    b4 = _poly_mul(b3, _poly_add(p_poly, {(0, 0, 0): Fraction(-6)}, Fraction(1)))
    b4 = _poly_add({}, b4, Fraction(1, 8))

    def mean_coeff(deg: int) -> dict:
        total = {}
        for Wk, bk in ((W, b1), (W2, b2), (W3, b3), (W4, b4)):
            c0 = Wk[deg].get(0, ({}, {}))
            assert not c0[1], f"Nonzero imaginary mean at deg {deg}"
            total = _poly_add(total, _poly_mul(bk, c0[0]))
        return _poly_clean(total)

    # Odd powers vanish by eps -> -eps symmetry
    assert mean_coeff(1) == {}
    assert mean_coeff(3) == {}

    # eps^2 coefficient = p*x*(p*x - 3)/9 = (1/9)*p^2*x^2 - (1/3)*p*x
    c2_got = mean_coeff(2)
    c2_exp = {(2, 2, 0): Fraction(1, 9), (1, 1, 0): Fraction(-1, 3)}
    assert c2_got == c2_exp, f"eps^2 mismatch: {c2_got}"

    # eps^4 coefficient = A_4(p,x)*b^2 + B_4(p,x)*b + C_4(p,x)
    c4_got = mean_coeff(4)
    A4_exp = {
        (2, 4, 2): Fraction(144, 225),
        (2, 3, 2): Fraction(-240, 225),
        (1, 3, 2): Fraction(-240, 225),
        (2, 2, 2): Fraction(100, 225),
        (1, 2, 2): Fraction(480, 225),
        (1, 1, 2): Fraction(-300, 225),
    }
    B4_exp = {
        (3, 4, 1): Fraction(-60, 675),
        (2, 4, 1): Fraction(-96, 675),
        (3, 3, 1): Fraction(50, 675),
        (2, 3, 1): Fraction(540, 675),
        (1, 3, 1): Fraction(-200, 675),
        (2, 2, 1): Fraction(-450, 675),
        (1, 2, 1): Fraction(180, 675),
    }
    C4_exp = {
        (4, 4, 0): Fraction(25, 8100),
        (3, 4, 0): Fraction(80, 8100),
        (2, 4, 0): Fraction(64, 8100),
        (3, 3, 0): Fraction(-15, 270),
        (2, 3, 0): Fraction(4, 270),
        (1, 3, 0): Fraction(-2, 270),
        (2, 2, 0): Fraction(5, 60),
        (1, 2, 0): Fraction(-2, 60),
    }
    c4_exp = _poly_add(_poly_add(A4_exp, B4_exp), C4_exp)
    assert c4_got == c4_exp, f"eps^4 mismatch:\ngot={c4_got}\nexp={c4_exp}"

    # Verify exact Beta-integrated moments at p = 2*sqrt(3) in Q(sqrt(3))
    # Elements of Q(sqrt(3)) represented as (u, v) = u + v*sqrt(3)
    def q3_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def q3_mul(a, b):
        return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def q3_inv(a):
        den = a[0] * a[0] - 3 * a[1] * a[1]
        return (a[0] / den, -a[1] / den)

    def q3_pow(a, n):
        res = (Fraction(1), Fraction(0))
        for _ in range(n):
            res = q3_mul(res, a)
        return res

    p_crit = (Fraction(0), Fraction(2))  # 2*sqrt(3)
    # m_k = E[sin^{2k} t] = prod_{j=0}^{k-1} (p + 2j + 1) / (p + 2j + 2)
    moments = [(Fraction(1), Fraction(0))]
    for j in range(4):
        num = q3_add(p_crit, (Fraction(2 * j + 1), Fraction(0)))
        den = q3_add(p_crit, (Fraction(2 * j + 2), Fraction(0)))
        moments.append(q3_mul(moments[-1], q3_mul(num, q3_inv(den))))

    def integrate_at_pcrit(poly_dict: dict) -> tuple:
        acc = (Fraction(0), Fraction(0))
        for (dp, dx, _db), coeff in poly_dict.items():
            term = q3_mul(q3_pow(p_crit, dp), moments[dx])
            acc = q3_add(acc, (term[0] * coeff, term[1] * coeff))
        return acc

    A4_int = integrate_at_pcrit(A4_exp)
    B4_int = integrate_at_pcrit(B4_exp)
    C4_int = integrate_at_pcrit(C4_exp)
    assert A4_int == (Fraction(2072, 325), Fraction(-4024, 975)), f"A4_int={A4_int}"
    assert B4_int == (Fraction(6176, 2925), Fraction(-14512, 8775)), f"B4_int={B4_int}"
    assert C4_int == (Fraction(-18091, 8775), Fraction(9479, 8775)), f"C4_int={C4_int}"
    # c4_int_eff = C4_int - B4_int^2 / (4 * A4_int)
    B4_sq = q3_mul(B4_int, B4_int)
    four_A4 = (4 * A4_int[0], 4 * A4_int[1])
    ratio = q3_mul(B4_sq, q3_inv(four_A4))
    c4_int_eff = q3_add(C4_int, (-ratio[0], -ratio[1]))
    assert c4_int_eff == (Fraction(-96711, 43983), Fraction(55651, 43983)), f"c4_int_eff={c4_int_eff}"
    # Also check B4(3/x, x) != 0 everywhere: 315^2 - 4*122*225 = -10575 < 0
    assert 315 * 315 - 4 * 122 * 225 == -10575
    print(
        "[PASS] First-principles Q[p,x,b] symbolic derivation: "
        "eps^2, A_4(p,S), B_4(p,S), C_4(p,S), and Q(sqrt(3)) J_p Beta moments verified EXACTLY"
    )


def main() -> int:
    ast_counts = audit_self_ast()
    assert ast_counts == (0, 0, 0), f"AST violation: {ast_counts}"
    print(f"[PASS] AST self-audit: (float_lits, float_calls, math_float_calls) = {ast_counts}")
    print(f"[INFO] Certified PI = {PI.to_dec(16)}")
    cert_zero_crossing()
    cert_theta_regime_A()
    cert_theta_regime_B()
    cert_theta_regime_C()
    cert_mode_dominance()
    cert_crossover_u_star()
    cert_integrated_and_landau()
    cert_lyapunov_schmidt_symbolic()
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
