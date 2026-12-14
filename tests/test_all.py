"""
Pytest verification suite (run with `pytest -W error`) including adversarial
negative controls for:
  "Sharp Mean-Chord Isoperimetric Thresholds, Local Stability Boundaries,
   and Tricritical Bifurcations for p > 2" (Exner-Harrell-Loss 2006 problem).
"""

import pathlib
import sys
import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check as hpc  # noqa: E402
import mpmath as mp  # noqa: E402


def test_ast_zero_float_self_audit():
    counts = vzf.audit_self_ast()
    assert counts == (0, 0, 0)


def test_ast_negative_controls_catch_floats():
    # Adversarial negative control 1: float literal must be caught
    assert vzf.audit_self_ast("x = 1.5\n") == (1, 0, 0)
    # Adversarial negative control 2: float() cast must be caught
    assert vzf.audit_self_ast("x = float(3)\n") == (0, 1, 0)
    # Adversarial negative control 3: math.sin() float call must be caught
    assert vzf.audit_self_ast("import math\nx = math.sin(1)\n") == (0, 0, 1)
    # Allowed exact integer math functions must pass
    assert vzf.audit_self_ast("import math\nx = math.isqrt(9) + math.gcd(6, 9) + math.factorial(4)\n") == (0, 0, 0)


def test_interval_domain_guards():
    # Adversarial negative control: |y| >= 1 must raise AssertionError in iv_ln_1_plus_y
    with pytest.raises(AssertionError):
        vzf.iv_ln_1_plus_y(vzf.ONE)
    with pytest.raises(AssertionError):
        vzf.iv_ln_1_plus_y(-vzf.ONE)
    # Adversarial negative control: q = 1 (|y| = 1) must raise AssertionError in iv_atan_unit_recip
    with pytest.raises(AssertionError):
        vzf.iv_atan_unit_recip(1)
    # Adversarial negative control: division by interval containing 0 must raise
    with pytest.raises(AssertionError):
        vzf.Iv(-1, 1).inv()
    # Adversarial negative control: sqrt of negative interval must raise
    with pytest.raises(AssertionError):
        vzf.Iv(-10, -1).sqrt()


def test_zero_float_theta_all_regimes():
    vzf.cert_zero_crossing()
    vzf.cert_theta_regime_A()
    boxes = vzf.cert_theta_regime_B()
    assert boxes > 0
    vzf.cert_theta_regime_C()


def test_zero_float_mode_dominance():
    boxes = vzf.cert_mode_dominance()
    assert boxes > 0


def test_mode_dominance_negative_control_k2_equality():
    # Adversarial negative control: at k = 2 (a = 1/2), D(u, 1/2) == 0 identically!
    a_half = vzf.Iv.from_rat(1, 2)
    for num in [1, 2, 3]:
        u_iv = vzf.Iv.from_int(num)
        val = vzf.eval_D_interval(u_iv, a_half)
        assert val.lo <= 0 <= val.hi, f"Expected 0 in D({num}, 1/2), got {val.to_dec()}"


def test_zero_float_crossover_and_integrated():
    vzf.cert_crossover_u_star()
    vzf.cert_integrated_and_landau()
    vzf.cert_lyapunov_schmidt_symbolic()


def test_crossover_negative_control_sign_flip():
    # Adversarial negative control: h(u) MUST change sign between u_*^- and u_*^+
    h_lo = vzf.eval_h_crossover(vzf.Iv.from_rat(2071124, 1000000))
    h_hi = vzf.eval_h_crossover(vzf.Iv.from_rat(2071125, 1000000))
    assert h_lo.lo > 0 and h_hi.hi < 0
    # At u = pi, h(pi) < 0 strictly (continuous bifurcation beats needle at u = pi)
    assert vzf.eval_h_crossover(vzf.PI).hi < 0
    # At u = pi/2, h(pi/2) > 0 strictly (needle beats circle before local instability)
    assert vzf.eval_h_crossover(vzf.HALF_PI).lo > 0


def test_theta_negative_control_p_above_3():
    # Adversarial negative control: for p = 3.05 > 3, Theta(alpha, p) DOES cross below pi/2,
    # confirming p = 3 is sharp and our period-function obstruction fails for p > 3!
    mp.mp.dps = 50
    half_pi = mp.pi / 2
    assert hpc.theta_hp(mp.mpf("0.8"), mp.mpf("3.05")) < half_pi
    assert hpc.theta_hp(mp.mpf("0.2"), mp.mpf("3.05")) > half_pi


def test_tricritical_subcritical_and_supercritical_controls():
    # Adversarial negative control: verify exact sign flip of c4_eff across S^2 = 15/19
    mp.mp.dps = 50
    def c4_eff(S_sq):
        return -(S_sq - 3) * (2 * S_sq - 3) * (14 * S_sq - 15) * (19 * S_sq - 15) / (324 * S_sq * (4 * S_sq - 5))
    assert c4_eff(mp.mpf(15) / 19) == 0
    assert c4_eff(mp.mpf(14) / 19) > 0  # subcritical for S^2 < 15/19
    assert c4_eff(mp.mpf(16) / 19) < 0  # supercritical for S^2 > 15/19
    assert c4_eff(mp.mpf(1)) == -mp.mpf(2) / 81  # antipodal u = pi


def test_hp_check_50dps_full():
    assert hpc.main() == 0
