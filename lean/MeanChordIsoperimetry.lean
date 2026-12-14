/-
  MeanChordIsoperimetry.lean
  Lean 4.36.0 Init-only formalization of the exact algebraic and integer
  core theorems in:
    "Sharp Mean-Chord Isoperimetric Thresholds and Complete Refutation of
     Local Circular Stability for p > 2" (Exner-Harrell-Loss 2006 problem).

  Constraints:
    - Zero external dependencies (Init-only).
    - Zero sorry, zero admit, zero native_decide.
    - -DwarningAsError=true.
    - All axioms strictly contained in {propext, Quot.sound}.
-/

namespace MeanChordIsoperimetry

/-- Exact quartic factorization underlying the Beltrami first integral at p = 3:
    r * ((1 + a + a^2 + a^3) - r^3) - a * (1 + a + a^2)
    = (1 - r) * (r - a) * (r^2 + (1 + a) * r + (1 + a + a^2)).
    Proved over Int (hence universally over every commutative ring). -/
theorem beltrami_quartic_factorization (a r : Int) :
    r * ((1 + a + a * a + a * a * a) - r * r * r) - a * (1 + a + a * a) =
      (1 - r) * (r - a) * (r * r + (1 + a) * r + (1 + a + a * a)) := by
  have h1 : r * ((1 + a + a * a + a * a * a) - r * r * r) - a * (1 + a + a * a) =
      r + a * r + a * a * r + a * a * a * r - r * r * r * r - a - a * a - a * a * a := by
    simp only [Int.mul_sub, Int.mul_add, Int.mul_one]
    have e1 : r * a = a * r := Int.mul_comm r a
    have e2 : r * (a * a) = a * a * r := Int.mul_comm r (a * a)
    have e3 : r * (a * a * a) = a * a * a * r := Int.mul_comm r (a * a * a)
    have e4 : r * (r * r * r) = r * r * r * r := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
    have e5 : a * (a * a) = a * a * a := (Int.mul_assoc a a a).symm
    rw [e1, e2, e3, e4, e5]
    omega
  have h2 : (1 - r) * (r - a) * (r * r + (1 + a) * r + (1 + a + a * a)) =
      r + a * r + a * a * r + a * a * a * r - r * r * r * r - a - a * a - a * a * a := by
    calc
      (1 - r) * (r - a) * (r * r + (1 + a) * r + (1 + a + a * a))
          = (r - a - r * r + r * a) * (r * r + r + a * r + 1 + a + a * a) := by
              have hl : (1 - r) * (r - a) = r - a - r * r + r * a := by
                rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
                omega
              have hr : r * r + (1 + a) * r + (1 + a + a * a) =
                  r * r + r + a * r + 1 + a + a * a := by
                rw [Int.add_mul, Int.one_mul]
                omega
              rw [hl, hr]
      _ = r + a * r + a * a * r + a * a * a * r - r * r * r * r - a - a * a - a * a * a := by
              simp only [Int.add_mul, Int.sub_mul, Int.mul_add]
              have c1 : a * r = r * a := Int.mul_comm a r
              have c2 : a * (r * r) = r * r * a := Int.mul_comm a (r * r)
              have c3 : r * a * r = a * (r * r) := by
                rw [Int.mul_assoc, Int.mul_comm a r, ← Int.mul_assoc, Int.mul_comm (r * r) a]
              have c4 : a * (a * r) = a * a * r := (Int.mul_assoc a a r).symm
              have c5 : r * a * (a * r) = a * a * (r * r) := by
                calc
                  r * a * (a * r) = r * (a * (a * r)) := Int.mul_assoc r a (a * r)
                  _ = r * (a * a * r) := by rw [← Int.mul_assoc a a r]
                  _ = (a * a * r) * r := Int.mul_comm r (a * a * r)
                  _ = a * a * (r * r) := Int.mul_assoc (a * a) r r
              have c6 : r * r * (a * r) = a * (r * r * r) := by
                calc
                  r * r * (a * r) = (r * r) * (r * a) := by rw [Int.mul_comm a r]
                  _ = ((r * r) * r) * a := (Int.mul_assoc (r * r) r a).symm
                  _ = a * (r * r * r) := Int.mul_comm (r * r * r) a
              have c7 : r * a * (r * r) = a * (r * r * r) := by
                calc
                  r * a * (r * r) = a * r * (r * r) := by rw [Int.mul_comm r a]
                  _ = a * (r * (r * r)) := Int.mul_assoc a r (r * r)
                  _ = a * (r * r * r) := by rw [← Int.mul_assoc r r r]
              have c8 : r * r * (a * a) = a * a * (r * r) := Int.mul_comm (r * r) (a * a)
              have c9 : r * (a * r) = a * (r * r) := by
                rw [Int.mul_comm a r, ← Int.mul_assoc, Int.mul_comm (r * r) a]
              have c10 : r * (r * r) = r * r * r := (Int.mul_assoc r r r).symm
              have c11 : r * r * (r * r) = r * r * r * r := (Int.mul_assoc (r * r) r r).symm
              have c12 : r * a * (a * a) = a * a * a * r := by
                calc
                  r * a * (a * a) = a * r * (a * a) := by rw [Int.mul_comm r a]
                  _ = (a * a) * (a * r) := Int.mul_comm (a * r) (a * a)
                  _ = ((a * a) * a) * r := (Int.mul_assoc (a * a) a r).symm
              have c13 : r * (a * a) = a * a * r := Int.mul_comm r (a * a)
              have c14 : r * a * a = a * a * r := by
                rw [Int.mul_comm r a, Int.mul_assoc, Int.mul_comm r a, ← Int.mul_assoc]
              have c15 : a * (a * a) = a * a * a := (Int.mul_assoc a a a).symm
              have c16 : r * 1 = r := Int.mul_one r
              have c17 : a * 1 = a := Int.mul_one a
              have c18 : r * r * 1 = r * r := Int.mul_one (r * r)
              have c19 : r * a * 1 = r * a := Int.mul_one (r * a)
              rw [c16, c17, c18, c19, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
              omega
  rw [h1, h2]

/-- Exact zero-crossing inequality: (355/113)^3 < 32, certifying pi^3 / 32 < 1
    given pi < 355/113. -/
theorem zero_crossing_rational_margin : 355 ^ 3 < 32 * 113 ^ 3 := by
  decide

/-- Regime A algebraic inequalities for Theta(alpha) > pi/2 on alpha in (0, 1/200]. -/
theorem theta_regime_A_cube_bounds :
    4 * 5 ^ 3 < 8 ^ 3 ∧ 1006 * 1000 ^ 3 < 4000 * 632 ^ 3 ∧ 219 * 1006 < 220800 := by
  decide

/-- Exact Regime I Cauchy-Schwarz margin for mode dominance p_k(2t) > 3/sin^2(t):
    for any integer x >= 5 (and scaled rationals), x*(x - 1) - 3*(1 + x) >= 2.
    Proved in homogeneous integer form for x = p / q with p >= 5 * q and q > 0. -/
theorem mode_dominance_regime_I_margin (p q : Int) (hq : 0 < q) (hx : 5 * q ≤ p) :
    2 * q * q ≤ p * (p - q) - 3 * q * (q + p) := by
  have h_id : p * (p - q) - 3 * q * (q + p) - 2 * q * q = (p - 5 * q) * (p + q) := by
    have h1 : p * (p - q) = p * p - p * q := Int.mul_sub p p q
    have h2 : 3 * q * (q + p) = 3 * q * q + 3 * q * p := Int.mul_add (3 * q) q p
    have h3 : (p - 5 * q) * (p + q) = p * p + p * q - 5 * q * p - 5 * q * q := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      omega
    have h4 : q * p = p * q := Int.mul_comm q p
    have h5 : 3 * q * p = 3 * (p * q) := by rw [Int.mul_assoc, h4]
    have h6 : 5 * q * p = 5 * (p * q) := by rw [Int.mul_assoc, h4]
    have h7 : 3 * q * q = 3 * (q * q) := Int.mul_assoc 3 q q
    have h8 : 5 * q * q = 5 * (q * q) := Int.mul_assoc 5 q q
    have h9 : 2 * q * q = 2 * (q * q) := Int.mul_assoc 2 q q
    rw [h1, h2, h3, h5, h6, h7, h8, h9]
    omega
  have hp1 : 0 ≤ p - 5 * q := by omega
  have hp2 : 0 ≤ p + q := by omega
  have hprod : 0 ≤ (p - 5 * q) * (p + q) := Int.mul_nonneg hp1 hp2
  omega

/-- Exact mode-k=2 Wallis/Beta sign numerator for the integrated chord energy J_p:
    p * (p + 3) - 3 * (p + 4) = p^2 - 12. -/
theorem integrated_mode2_sign_identity (p : Int) :
    p * (p + 3) - 3 * (p + 4) = p * p - 12 := by
  rw [Int.mul_add, Int.mul_add]
  omega

/-- Exact higher-mode stability for J_p at ALL k >= 3 and ALL p with p^2 <= 12:
    (p / 4) * (1 / (k + 1)^2 + 1 / (k - 1)^2) < 1 / 2.
    In cleared integer denominators for k >= 3:
      1 / (k + 1)^2 + 1 / (k - 1)^2 <= 1 / 16 + 1 / 4 = 5 / 16,
    and (p / 4) * (5 / 16) < 1 / 2 <=> 5 * p < 32 <=> 25 * p^2 < 1024,
    which holds since p^2 <= 12 implies 25 * p^2 <= 300 < 1024! -/
theorem integrated_higher_mode_sum_bound (k : Nat) (hk : 3 ≤ k) :
    16 * ((k - 1) * (k - 1) + (k + 1) * (k + 1)) ≤ 5 * ((k + 1) * (k + 1) * ((k - 1) * (k - 1))) := by
  -- Write k = m + 3 for m : Nat
  obtain ⟨m, rfl⟩ : ∃ m : Nat, k = m + 3 := ⟨k - 3, by omega⟩
  have hsub : m + 3 - 1 = m + 2 := by omega
  rw [hsub]
  -- Expand as explicit sum of nonnegative Nat terms
  -- RHS - LHS = 5*(m+4)^2*(m+2)^2 - 16*((m+2)^2 + (m+4)^2)
  -- At m = 0: 5*16*4 - 16*(4+16) = 320 - 320 = 0!
  -- General m: 5*m^4 + 60*m^3 + 228*m^2 + 288*m >= 0!
  have h_lhs : 16 * ((m + 2) * (m + 2) + (m + 4) * (m + 4)) =
      32 * (m * m) + 192 * m + 320 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have h_rhs : 5 * ((m + 4) * (m + 4) * ((m + 2) * (m + 2))) =
      5 * (m * m * m * m) + 60 * (m * m * m) + 260 * (m * m) + 480 * m + 320 := by
    have ha : (m + 4) * (m + 4) = m * m + 8 * m + 16 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hb : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [ha, hb]
    simp only [Nat.add_mul, Nat.mul_add]
    have e1 : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
    have e2 : m * m * (m * m) = m * m * m * m := (Nat.mul_assoc (m * m) m m).symm
    have e3 : 8 * m * (m * m) = 8 * (m * m * m) := by rw [Nat.mul_assoc, e1]
    have e4 : m * m * (4 * m) = 4 * (m * m * m) := by
      rw [Nat.mul_comm (m * m) (4 * m), Nat.mul_assoc, e1]
    have e5 : 8 * m * (4 * m) = 32 * (m * m) := by
      calc
        8 * m * (4 * m) = 8 * (m * (4 * m)) := Nat.mul_assoc 8 m (4 * m)
        _ = 8 * (4 * (m * m)) := by rw [Nat.mul_left_comm m 4 m]
        _ = 32 * (m * m) := by rw [← Nat.mul_assoc]
    have e6 : m * m * 4 = 4 * (m * m) := Nat.mul_comm (m * m) 4
    have e7 : 16 * (m * m) = 16 * (m * m) := rfl
    rw [e2, e3, e4, e5, e6]
    omega
  rw [h_lhs, h_rhs]
  omega

/-- Exact integer margin for higher-mode J_p stability at p^2 <= 12: 25 * 12 < 1024. -/
theorem integrated_higher_mode_p_margin : 25 * 12 < 1024 := by
  decide

/-- Exact supercritical 4th-order Landau negativity for ALL u in (0, pi]:
    450 - 270 * s - 44 * s^2 >= 136 > 0 for all s = sin^2(u/2) in [0, 1].
    Proved in homogeneous integer form for s = p / q with 0 <= p <= q and q > 0. -/
theorem landau_pointwise_supercritical (p q : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    136 * q * q ≤ 450 * q * q - 270 * p * q - 44 * p * p := by
  have h1 : p * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hpq (by omega)
  have h2 : p * p ≤ p * q := Int.mul_le_mul_of_nonneg_left hpq hp0
  have h3 : p * p ≤ q * q := Int.le_trans h2 h1
  have e1 : 136 * q * q = 136 * (q * q) := Int.mul_assoc 136 q q
  have e2 : 450 * q * q = 450 * (q * q) := Int.mul_assoc 450 q q
  have e3 : 270 * p * q = 270 * (p * q) := Int.mul_assoc 270 p q
  have e4 : 44 * p * p = 44 * (p * p) := Int.mul_assoc 44 p p
  rw [e1, e2, e3, e4]
  omega

/-- Exact supercritical 4th-order Landau negativity for integrated J_p at p = 2*sqrt(3)
    along the single-mode ansatz: (9479 * sqrt(3) - 18091) / 8775 < 0. -/
theorem landau_integrated_supercritical : 3 * 9479 ^ 2 < 18091 ^ 2 := by
  decide

/-- Exact Lyapunov-Schmidt effective quartic negativity for integrated J_p at p = 2*sqrt(3)
    after slaving the unique resonant mode sin(4s):
    (55651 * sqrt(3) - 96711) / 43983 < 0  <=>  3 * 55651^2 < 96711^2. -/
theorem landau_integrated_effective_supercritical : 3 * 55651 ^ 2 < 96711 ^ 2 := by
  decide

/-- Exact Lyapunov-Schmidt effective quartic algebraic identity at criticality p = 3 / x (x = S^2):
    Cleared-denominator identity for C_crit - B_crit^2 / (4 * A_crit) =
      -(x - 3) * (2*x - 3) * (14*x - 15) * (19*x - 15) / (324 * x * (4*x - 5)).
    With A = 16*x*(4*x-5)/25, B = -4*(122*x^2-315*x+225)/225, C = (2*x+15)*(11*x-15)/450,
    multiplying both sides by 8100 * x * (4*x - 5) gives the exact integer polynomial identity
    valid for all x : Int (hence over every commutative ring). -/
private theorem mul_coeff (a b c : Int) (h : a * b = c) (y : Int) : a * (b * y) = c * y := by
  rw [← Int.mul_assoc, h]

theorem lyapunov_schmidt_effective_identity (x : Int) :
    (2 * x + 15) * (11 * x - 15) * (18 * x * (4 * x - 5))
      - (122 * x * x - 315 * x + 225) * (122 * x * x - 315 * x + 225)
    = -25 * (x - 3) * (2 * x - 3) * (14 * x - 15) * (19 * x - 15) := by
  have h1 : (2 * x + 15) * (11 * x - 15) = (22 * x + 135) * x - 225 := by
    simp only [Int.add_mul, Int.mul_sub]
    have e1 : 2 * x * (11 * x) = 22 * x * x := by
      rw [Int.mul_assoc, Int.mul_left_comm x 11 x, mul_coeff 2 11 22 rfl, ← Int.mul_assoc]
    have e2 : 2 * x * 15 = 30 * x := by rw [Int.mul_comm _ 15, mul_coeff 15 2 30 rfl]
    have e3 : 15 * (11 * x) = 165 * x := mul_coeff 15 11 165 rfl x
    rw [e1, e2, e3]; omega
  have h2 : 18 * x * (4 * x - 5) = (72 * x - 90) * x := by
    simp only [Int.sub_mul, Int.mul_sub]
    have e1 : 18 * x * (4 * x) = 72 * x * x := by
      rw [Int.mul_assoc, Int.mul_left_comm x 4 x, mul_coeff 18 4 72 rfl, ← Int.mul_assoc]
    have e2 : 18 * x * 5 = 90 * x := by rw [Int.mul_comm _ 5, mul_coeff 5 18 90 rfl]
    rw [e1, e2]
  have quad_mul : ∀ (a b c d : Int),
      (a * x + b) * (c * x + d) = (a * c * x + (a * d + b * c)) * x + b * d := by
    intro a b c d
    simp only [Int.add_mul, Int.mul_add]
    have q1 : a * x * (c * x) = a * c * x * x := by
      rw [Int.mul_assoc a x (c * x), Int.mul_left_comm x c x, ← Int.mul_assoc a c (x * x), ← Int.mul_assoc (a * c) x x]
    have q2 : a * x * d = a * d * x := by
      rw [Int.mul_assoc a x d, Int.mul_comm x d, ← Int.mul_assoc a d x]
    have q3 : b * (c * x) = b * c * x := (Int.mul_assoc b c x).symm
    rw [q1, q2, q3]; omega
  have poly2_mul : ∀ (a2 a1 a0 b2 b1 b0 : Int),
      ((a2 * x + a1) * x + a0) * ((b2 * x + b1) * x + b0) =
      ((((a2 * b2 * x + (a2 * b1 + a1 * b2)) * x + (a2 * b0 + a1 * b1 + a0 * b2)) * x
        + (a1 * b0 + a0 * b1)) * x + a0 * b0) := by
    intro a2 a1 a0 b2 b1 b0
    have hP : ((a2 * x + a1) * x + a0) * ((b2 * x + b1) * x + b0) =
        (((a2 * x + a1) * (b2 * x + b1)) * x + ((a2 * x + a1) * b0 + a0 * (b2 * x + b1))) * x + a0 * b0 := by
      exact quad_mul (a2 * x + a1) a0 (b2 * x + b1) b0
    rw [hP, quad_mul a2 a1 b2 b1]
    simp only [Int.add_mul, Int.mul_add]
    have s1 : a2 * x * b0 = a2 * b0 * x := by rw [Int.mul_assoc, Int.mul_comm x b0, ← Int.mul_assoc]
    have s2 : a0 * (b2 * x) = a0 * b2 * x := (Int.mul_assoc a0 b2 x).symm
    rw [s1, s2]
    omega
  have hlhs_form : (2 * x + 15) * (11 * x - 15) * (18 * x * (4 * x - 5)) =
      ((22 * x + 135) * x + (-225)) * ((72 * x + (-90)) * x + 0) := by
    rw [h1, h2]
    have ha : (22 * x + 135) * x - 225 = (22 * x + 135) * x + (-225) := by omega
    have hb : (72 * x - 90) * x = (72 * x + (-90)) * x + 0 := by
      have hc : 72 * x - 90 = 72 * x + (-90) := by omega
      rw [hc, Int.add_zero]
    rw [ha, hb]
  have h3_form : (122 * x * x - 315 * x + 225) * (122 * x * x - 315 * x + 225) =
      ((122 * x + (-315)) * x + 225) * ((122 * x + (-315)) * x + 225) := by
    have e : 122 * x * x - 315 * x + 225 = (122 * x + (-315)) * x + 225 := by
      simp only [Int.add_mul, Int.neg_mul]; omega
    rw [e]
  have hr1 : (x - 3) * (2 * x - 3) = (2 * x + (-9)) * x + 9 := by
    have ea : x - 3 = 1 * x + (-3) := by omega
    have eb : 2 * x - 3 = 2 * x + (-3) := by omega
    rw [ea, eb, quad_mul 1 (-3) 2 (-3)]
    rfl
  have hr2 : (14 * x - 15) * (19 * x - 15) = (266 * x + (-495)) * x + 225 := by
    have ea : 14 * x - 15 = 14 * x + (-15) := by omega
    have eb : 19 * x - 15 = 19 * x + (-15) := by omega
    rw [ea, eb, quad_mul 14 (-15) 19 (-15)]
    rfl
  have hrhs_form : -25 * (x - 3) * (2 * x - 3) * (14 * x - 15) * (19 * x - 15) =
      ((-50 * x + 225) * x + (-225)) * ((266 * x + (-495)) * x + 225) := by
    have a : -25 * (x - 3) * (2 * x - 3) * (14 * x - 15) * (19 * x - 15) =
        ((-25) * ((x - 3) * (2 * x - 3))) * ((14 * x - 15) * (19 * x - 15)) := by
      simp only [Int.mul_assoc]
    rw [a, hr1, hr2]
    have sc : (-25) * ((2 * x + (-9)) * x + 9) = (-50 * x + 225) * x + (-225) := by
      simp only [Int.mul_add, Int.add_mul]
      have c1 : (-25 : Int) * (2 * x * x) = -50 * x * x := by
        rw [Int.mul_assoc 2 x x, mul_coeff (-25) 2 (-50) rfl, ← Int.mul_assoc]
      have c2 : (-25 : Int) * ((-9) * x) = 225 * x := mul_coeff (-25) (-9) 225 rfl x
      rw [c1, c2]; omega
    rw [sc]
  rw [hlhs_form, h3_form, hrhs_form, poly2_mul, poly2_mul, poly2_mul]
  have k : ∀ (a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : Int),
      a4 = b4 → a3 = b3 → a2 = b2 → a1 = b1 → a0 = b0 →
      ((((a4 * x + a3) * x + a2) * x + a1) * x + a0) =
      ((((b4 * x + b3) * x + b2) * x + b1) * x + b0) := by
    intro a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 h4 h3' h2' h1' h0'
    rw [h4, h3', h2', h1', h0']
  have sub_horner : ∀ (a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : Int),
      ((((a4 * x + a3) * x + a2) * x + a1) * x + a0) -
      ((((b4 * x + b3) * x + b2) * x + b1) * x + b0) =
      (((((a4 - b4) * x + (a3 - b3)) * x + (a2 - b2)) * x + (a1 - b1)) * x + (a0 - b0)) := by
    intro a4 a3 a2 a1 a0 b4 b3 b2 b1 b0
    simp only [Int.sub_mul, Int.add_mul]; omega
  rw [sub_horner]
  exact k _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact small-u Regime IIa Maclaurin leading coefficient for mode dominance:
    (1/45) * (8/9)^2 * (5/9) = 64 / 6561. -/
theorem mode_dominance_c4_min_exact : 1 * 8 ^ 2 * 5 * 6561 = 64 * (45 * 9 ^ 2 * 9) := by
  decide

end MeanChordIsoperimetry
