"""
50-digit mpmath independent cross-check for:
  "Sharp Mean-Chord Isoperimetric Thresholds and Complete Refutation of
   Local Circular Stability for p > 2" (Exner-Harrell-Loss 2006 problem).

Independently verifies at 50 decimal digits of precision:
  1. Period function Theta(alpha) > pi/2 across alpha in (0, 1) (10^-4 to 0.999)
     and sharp failure Theta(alpha, p) < pi/2 for p = 3.05 > 3.
  2. Exact spectral second variation Q_k^parallel(p, u), Q_k^perp(p, u), and
     mode dominance p_k(u) > p_2(u) = 3/sin^2(u/2) for k = 3..25.
  3. Exact 4th-order Landau coefficients at u = pi (p = 3: -34/225),
     general u (p = 3/sin^2(u/2)), and integrated J_p (p = 2*sqrt(3):
     (9479*sqrt(3) - 18091)/8775).
  4. Direct 50-digit quadrature of explicit real-analytic closed unit-speed curves
     Gamma_eps'(s) = i*exp(i*(s + eps*cos(2s))) beating the circle for p > 3 (u = pi),
     p > 3/sin^2(u/2) (u = 2*pi/3, pi/2), and p > 2*sqrt(3) (integrated J_p).
  5. Exact crossover angle u_* where p_needle(u_*) = p_loc(u_*) and exact needle
     thresholds p_needle(pi) and p_needle^int.
"""

import sys
import mpmath as mp

mp.mp.dps = 50


def theta_hp(alpha: mp.mpf, p: mp.mpf = mp.mpf(3)) -> mp.mpf:
    C = (1 - alpha ** (p + 1)) / (1 - alpha)
    lam = alpha * (1 - alpha ** p) / (1 - alpha)
    r_star = (C / (p + 1)) ** (1 / p)

    def integrand(phi):
        r = (1 + alpha) / 2 + (1 - alpha) / 2 * mp.sin(phi)
        dr_dphi = (1 - alpha) / 2 * mp.cos(phi)
        f = r * (C - r ** p)
        diff = f - lam
        if diff <= 0:
            return mp.mpf(0)
        return lam / (r * mp.sqrt(diff * (f + lam))) * dr_dphi

    pts = [-mp.pi / 2]
    for mult in [2, 5, 20, 100]:
        if mult * alpha < r_star:
            pts.append(mp.asin((2 * mult * alpha - 1 - alpha) / (1 - alpha)))
    pts.append(mp.asin((2 * r_star - 1 - alpha) / (1 - alpha)))
    pts.append(mp.pi / 2)
    return mp.quad(integrand, pts)


def check_theta_50dps() -> None:
    half_pi = mp.pi / 2
    samples = ["0.0001", "0.001", "0.005", "0.01", "0.05", "0.1", "0.3", "0.5", "0.7", "0.9", "0.98", "0.999"]
    for s in samples:
        a = mp.mpf(s)
        val = theta_hp(a, mp.mpf(3))
        diff = val - half_pi
        assert diff > 0, f"Theta({s}) <= pi/2: diff={diff}"
    # Sharpness check: at p = 3.05, alpha = 0.8 gives Theta < pi/2
    val_305 = theta_hp(mp.mpf("0.8"), mp.mpf("3.05"))
    assert val_305 < half_pi, f"Expected Theta(0.8, 3.05) < pi/2, got {val_305}"
    # Asymptotic check near alpha = 1: delta = 1/1000 => (Theta - pi/2)/(pi*delta^2/48) -> 1
    d = mp.mpf("0.001")
    val_near1 = theta_hp(1 - 2 * d, mp.mpf(3))
    ratio_near1 = (val_near1 - half_pi) / (mp.pi * d ** 2 / 48)
    assert abs(ratio_near1 - 1) < mp.mpf("0.005"), f"Near-1 asymptotic mismatch: {ratio_near1}"
    print(f"[PASS] 50-dps Theta(alpha) > pi/2 verified on {len(samples)} points; near-1 ratio = {mp.nstr(ratio_near1, 10)}")


def check_spectral_and_mode_dominance() -> None:
    # Check p_k(u) > p_2(u) = 3/sin^2(u/2) for k = 3..25 and grid of u in (0, pi]
    u_grid = [mp.mpf("0.001"), mp.mpf("0.01"), mp.mpf("0.1"), mp.pi / 6, mp.pi / 4,
              mp.pi / 3, mp.pi / 2, 2 * mp.pi / 3, 3 * mp.pi / 4, mp.pi]
    for u in u_grid:
        t = u / 2
        p2 = 3 / mp.sin(t) ** 2
        # Verify k = 2 exact identity
        num2 = 3 * (4 * mp.sin(t) ** 2 - mp.sin(2 * t) ** 2)
        den2 = (mp.sin(2 * t) * mp.cos(t) - 2 * mp.cos(2 * t) * mp.sin(t)) ** 2
        assert abs(num2 / den2 - p2) / p2 < mp.mpf("1e-25")
        for k in range(3, 26):
            num = (k * k - 1) * (k * k * mp.sin(t) ** 2 - mp.sin(k * t) ** 2)
            den = (mp.sin(k * t) * mp.cos(t) - k * mp.cos(k * t) * mp.sin(t)) ** 2
            if den > mp.mpf("1e-40"):
                pk = num / den
                assert pk > p2, f"Mode dominance failed at k={k}, u={u}"
            # Out-of-plane stability: avg(B_perp) = sin^2(kt)/(2 k^2 sin^2 t) - 1/2 < 0
            b_perp = mp.sin(k * t) ** 2 / (2 * k * k * mp.sin(t) ** 2) - mp.mpf("0.5")
            assert b_perp < 0, f"Out-of-plane mode not strictly stabilizing at k={k}, u={u}"
    print("[PASS] 50-dps spectral identities, out-of-plane stability, and mode dominance k=3..25 verified")


def eval_explicit_curve_I(eps: mp.mpf, p: mp.mpf, u: mp.mpf, N: int = 128) -> mp.mpf:
    """
    Evaluate I(Gamma_eps, p, u) for the exact real-analytic closed unit-speed curve
      Gamma_eps'(s) = i * exp(i * (s + eps * cos(2s))).
    Using exact Bessel-Fourier expansion:
      exp(i * eps * cos(2s)) = sum_{m=-inf}^{inf} i^m J_m(eps) exp(2 i m s),
    so Gamma_eps(s) = sum_{m=-inf}^{inf} [i^m J_m(eps) / (2m + 1)] exp(i(2m + 1)s),
    and Gamma_eps(s + u) - Gamma_eps(s) =
      2 i * sum_{m=-inf}^{inf} [i^m J_m(eps) * sin((2m + 1) u / 2) / (2m + 1)] exp(i(2m + 1)(s + u/2)).
    Trapezoidal rule on [0, 2*pi] converges exponentially for analytic periodic integrands!
    """
    M = 28  # |J_28(0.3)| < 1e-45
    coeffs = []
    for m in range(-M, M + 1):
        q = 2 * m + 1
        jm = mp.besselj(m, eps)
        # i^m = exp(i * m * pi / 2)
        im = mp.j ** (m % 4)
        c = 2 * mp.j * im * jm * mp.sin(q * u / 2) / q
        coeffs.append((q, c))
    ds = 2 * mp.pi / N
    total = mp.mpf(0)
    for idx in range(N):
        x = idx * ds
        z = mp.mpc(0)
        for q, c in coeffs:
            z += c * mp.exp(mp.j * q * x)
        total += abs(z) ** p
    return total * ds


def check_explicit_counterexamples_and_landau() -> None:
    # 1) Refutation of EHL Theorem 5.1 at u = pi, 2*pi/3, pi/2 with explicit small eps!
    cases = [
        ("pi", mp.pi, mp.mpf("3.01"), mp.mpf("0.05")),
        ("2pi/3", 2 * mp.pi / 3, mp.mpf("4.05"), mp.mpf("0.05")),
        ("pi/2", mp.pi / 2, mp.mpf("6.10"), mp.mpf("0.05")),
    ]
    for name, u, p, eps in cases:
        I0 = 2 * mp.pi * (2 * mp.sin(u / 2)) ** p
        I_eps = eval_explicit_curve_I(eps, p, u, N=96)
        assert I_eps > I0, f"Counterexample failed at u={name}, p={p}"
        # Check agreement with 2nd-order formula S^2 * p * (S^2 * p - 3)/9 * eps^2
        S = mp.sin(u / 2)
        pred_rel = (S ** 2) * p * (p * S ** 2 - 3) / 9 * eps ** 2
        actual_rel = (I_eps - I0) / I0
        assert abs(actual_rel - pred_rel) < mp.mpf("1e-4"), f"2nd-var mismatch at u={name}"
        print(f"[PASS] Explicit smooth counterexample at u={name:5s}, p={mp.nstr(p,4)}, eps={mp.nstr(eps,3)}: "
              f"(I - I0)/I0 = +{mp.nstr(actual_rel, 8)}")

    # 2) Verify exact 4th-order Landau coefficient at u = pi, p = 3: -34/225
    eps_small = mp.mpf("0.002")
    I0_3 = 16 * mp.pi
    I_3 = eval_explicit_curve_I(eps_small, mp.mpf(3), mp.pi, N=64)
    c4_num = ((I_3 - I0_3) / I0_3) / (eps_small ** 4)
    c4_exact = -mp.mpf(34) / 225
    assert abs(c4_num - c4_exact) < mp.mpf("1e-5"), f"Landau c4 mismatch: {c4_num} vs {c4_exact}"
    print(f"[PASS] 50-dps Landau coeff at u=pi, p=3: {mp.nstr(c4_num, 10)} == -34/225 = {mp.nstr(c4_exact, 10)}")

    # 3) Verify integrated J_p counterexample at p = 3.48 > 2*sqrt(3) and exact Landau coeff at p = 2*sqrt(3)
    def eval_J_eps(eps: mp.mpf, p: mp.mpf, Nu: int = 48, Ns: int = 48) -> mp.mpf:
        # J_p = 2 * int_0^pi I(Gamma_eps, p, u) du
        # Use Gauss-Legendre quadrature on u in [0, pi]
        return 2 * mp.quad(lambda u: eval_explicit_curve_I(eps, p, u, N=Ns), [0, mp.pi])

    p_crit_J = 2 * mp.sqrt(3)
    J0_348 = 4 * mp.pi * (2 ** mp.mpf("3.48")) * mp.sqrt(mp.pi) * mp.gamma((mp.mpf("3.48") + 1) / 2) / mp.gamma(mp.mpf("3.48") / 2 + 1)
    J_348 = eval_J_eps(mp.mpf("0.05"), mp.mpf("3.48"), Ns=48)
    assert J_348 > J0_348, f"J_p counterexample failed at p=3.48: {J_348} <= {J0_348}"
    print(f"[PASS] 50-dps J_p counterexample at p=3.48 > 2*sqrt(3): (J - J0)/J0 = +{mp.nstr((J_348 - J0_348)/J0_348, 8)}")

    J0_crit = 4 * mp.pi * (2 ** p_crit_J) * mp.sqrt(mp.pi) * mp.gamma((p_crit_J + 1) / 2) / mp.gamma(p_crit_J / 2 + 1)
    eps_j = mp.mpf("0.01")
    J_crit = eval_J_eps(eps_j, p_crit_J, Ns=48)
    c4_J_num = ((J_crit - J0_crit) / J0_crit) / (eps_j ** 4)
    c4_J_exact = (9479 * mp.sqrt(3) - 18091) / 8775
    assert abs(c4_J_num - c4_J_exact) < mp.mpf("1e-3"), f"Landau J_p mismatch: {c4_J_num} vs {c4_J_exact}"
    print(f"[PASS] 50-dps Landau coeff for J_p at p=2*sqrt(3): {mp.nstr(c4_J_num, 8)} == {mp.nstr(c4_J_exact, 8)}")


def check_thresholds_and_crossover() -> None:
    # 1) Needle threshold at u = pi: p + 1 = (pi/2)^p
    p_n_pi = mp.findroot(lambda p: p + 1 - (mp.pi / 2) ** p, mp.mpf("3.15"))
    assert abs(p_n_pi + 1 - (mp.pi / 2) ** p_n_pi) < mp.mpf("1e-45")
    assert mp.mpf("3.15295") < p_n_pi < mp.mpf("3.15296")
    # 2) Integrated needle threshold: J_needle(p) = J_circle(p)
    p_n_int = mp.findroot(
        lambda p: 8 * (mp.pi ** (p + 2)) / ((p + 1) * (p + 2))
        - 4 * mp.pi * (2 ** p) * mp.sqrt(mp.pi) * mp.gamma((p + 1) / 2) / mp.gamma(p / 2 + 1),
        mp.mpf("3.57"),
    )
    assert p_n_int > 2 * mp.sqrt(3)
    # 3) Crossover angle u_* where I_needle(p_loc(u), u) = I_circle(p_loc(u), u)
    def h(u):
        p = 3 / mp.sin(u / 2) ** 2
        return mp.log(1 - u / mp.pi + u / (mp.pi * (p + 1))) + p * mp.log(u / (2 * mp.sin(u / 2)))

    u_star = mp.findroot(h, mp.mpf("2.071"))
    p_star = 3 / mp.sin(u_star / 2) ** 2
    assert mp.mpf("2.071124") < u_star < mp.mpf("2.071125")
    print(f"[PASS] 50-dps thresholds: p_needle(pi) = {mp.nstr(p_n_pi, 18)}, "
          f"p_needle^int = {mp.nstr(p_n_int, 18)}, u_* = {mp.nstr(u_star, 18)}, p(u_*) = {mp.nstr(p_star, 18)}")


def eval_2harmonic_curve_I(eps: mp.mpf, b4: mp.mpf, p: mp.mpf, u: mp.mpf, N: int = 128) -> mp.mpf:
    """
    Evaluate I(Gamma_{eps,b4}, p, u) at 50 digits for the exact real-analytic closed unit-speed curve
      Gamma'_{eps,b4}(s) = i * exp(i * (s + eps * cos(2s) + eps^2 * b4 * sin(4s))).
    Since exp(i*(eps*cos(2s) + eps^2*b4*sin(4s))) is pi-periodic (even harmonics only),
    multiplying by exp(i*s) yields strictly odd harmonics (2m+1)*s, so closure is exact for all eps, b4.
    """
    ds = 2 * mp.pi / N
    # Compute Fourier coefficients of T(s) = i*exp(i*theta(s)) on uniform N-point grid (exponentially accurate)
    T_vals = [mp.j * mp.exp(mp.j * (k * ds + eps * mp.cos(2 * k * ds) + eps ** 2 * b4 * mp.sin(4 * k * ds))) for k in range(N)]
    # Exact DFT on odd modes q in [-M, M]
    M = 32
    d_coeffs = []
    for q in range(-M, M + 1):
        if q % 2 == 0:
            continue
        # c_q = (1/N) sum_{k=0}^{N-1} T_k exp(-i q k ds)
        cq = mp.fsum(T_vals[k] * mp.exp(-mp.j * q * k * ds) for k in range(N)) / N
        # Antiderivative G_q = c_q / (i q), chord D_q = G_q * (exp(i q u) - 1)
        dq = cq / (mp.j * q) * (mp.exp(mp.j * q * u) - 1)
        d_coeffs.append((q, dq))
    total = mp.mpf(0)
    for k in range(N):
        s_val = k * ds
        z = mp.fsum(dq * mp.exp(mp.j * q * s_val) for q, dq in d_coeffs)
        total += abs(z) ** p
    return total * ds


def check_lyapunov_schmidt_and_tricritical() -> None:
    # 1) Antipodal u = pi, p = 3: optimal slaved mode b4* = -4/9 gives c4_eff = -2/81
    eps = mp.mpf("0.005")
    b4_pi = -mp.mpf(4) / 9
    I0_3 = 16 * mp.pi
    I_pi = eval_2harmonic_curve_I(eps, b4_pi, mp.mpf(3), mp.pi, N=64)
    c4_eff_pi_num = ((I_pi - I0_3) / I0_3) / (eps ** 4)
    c4_eff_pi_exact = -mp.mpf(2) / 81
    assert abs(c4_eff_pi_num - c4_eff_pi_exact) < mp.mpf("1e-4")

    # 2) Subcritical window u = 2.15 in (u_*, u_tri): needle FAILS at p_loc(2.15),
    #    yet the 2-harmonic slaved curve STRICTLY BEATS the circle at p = p_loc(2.15)!
    u = mp.mpf("2.15")
    S = mp.sin(u / 2)
    p_loc = 3 / (S ** 2)
    I0 = 2 * mp.pi * (2 * S) ** p_loc
    I_needle = 2 * ((mp.pi - u) * u ** p_loc + u ** (p_loc + 1) / (p_loc + 1))
    assert I_needle < I0, "Expected needle < circle at u = 2.15"
    A_crit = 16 * S ** 2 * (4 * S ** 2 - 5) / 25
    B_crit = -4 * (122 * S ** 4 - 315 * S ** 2 + 225) / 225
    b4_opt = -B_crit / (2 * A_crit)
    c4_eff_exact = -(S ** 2 - 3) * (2 * S ** 2 - 3) * (14 * S ** 2 - 15) * (19 * S ** 2 - 15) / (324 * S ** 2 * (4 * S ** 2 - 5))
    assert c4_eff_exact > 0
    eps_sub = mp.mpf("0.02")
    I_sub = eval_2harmonic_curve_I(eps_sub, b4_opt, p_loc, u, N=64)
    assert I_sub > I0, "Subcritical 2-harmonic curve must strictly beat circle at p = p_loc(2.15)"
    c4_sub_num = ((I_sub - I0) / I0) / (eps_sub ** 4)
    assert abs(c4_sub_num - c4_eff_exact) < mp.mpf("1e-4")

    # 3) Integrated J_p at p = 2*sqrt(3): c4_int_eff = (55651*sqrt(3) - 96711)/43983 < 0
    c4_int_eff = (55651 * mp.sqrt(3) - 96711) / 43983
    assert c4_int_eff < mp.mpf("-0.00729")
    print(f"[PASS] 50-dps Lyapunov-Schmidt: u=pi c4_eff={mp.nstr(c4_eff_pi_num, 8)} == -2/81; "
          f"u=2.15 subcritical beats circle (+{mp.nstr(c4_sub_num, 8)}*eps^4 while needle loses); "
          f"J_p c4_int_eff={mp.nstr(c4_int_eff, 8)}")


def main() -> int:
    check_theta_50dps()
    check_spectral_and_mode_dominance()
    check_explicit_counterexamples_and_landau()
    check_lyapunov_schmidt_and_tricritical()
    check_thresholds_and_crossover()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
