# Sharp Mean-Chord Isoperimetric Thresholds, Local Stability Boundaries, and Tricritical Bifurcations for $p > 2$

Machine-checked companion repository for the resolution of the supercritical ($p > 2$) mean-chord isoperimetric problem of Exner, Harrell, and Loss (*Letters in Mathematical Physics* 75, 2006, 225 to 233; `arXiv:math-ph/0508060`).

## Main Results

1. **Exact Global Antipodal Resolution ($u = L/2$, all dimensions $d \ge 2$):**
   For every rectifiable closed loop $\Gamma \subset \mathbb{R}^d$ of length $L$, $I(\Gamma, p, L/2) \le L^{1+p}/\pi^p$ holds for all $p \in (0, 3]$ with equality iff $\Gamma$ is a planar circle, and fails for all $p > 3$ via real-analytic loops near the circle. Thus $p_{\mathrm{glob}}(L/2) = p_{\mathrm{loc}}(L/2) = 3$, yielding also the sharp $L^3$ moment inequality $\frac{1}{\pi}\int_0^\pi |g(s)|^3\,ds \le 1$ for anti-periodic $1$-Lipschitz curves in $\mathbb{R}^d$ ($d \ge 2$, versus $\pi^3/32$ for $d = 1$).
2. **Vacuity Diagnosis, Spectral Second Variation, and Exact $C^1$ Local Stability Boundary (all $u \in (0, L/2]$, all $d \ge 2$):**
   Proves that the hypothesis of Exner, Harrell, and Loss Theorem 5.1 admits no non-circular unit-speed family (so the theorem is vacuously true and cannot support the prose assertion of local circular maximality for all finite $p$), establishes strict out-of-plane stability ($d \ge 3$) and strict in-plane mode dominance $p_k(u) > p_2(u) = 3/\sin^2(\pi u/L)$ for all $k \ge 3$, proves strict $C^1$ local maximality on $(0, 3/\sin^2(\pi u/L))$, and refutes local maximality for all $p > p_{\mathrm{loc}}(u) = 3/\sin^2(\pi u/L)$.
3. **Exact Lyapunov-Schmidt Tricritical Point and Subcritical Global Failure:**
   Complete Lyapunov-Schmidt reduction (slaving the unique resonant mode $\sin(4s)$) yields $c_4^{\mathrm{eff}}(u) = -(S^2 - 3)(2S^2 - 3)(14S^2 - 15)(19S^2 - 15)/(324\,S^2(4S^2 - 5))$ ($S = \sin(\pi u/L)$), revealing the exact algebraic tricritical point $S_{\mathrm{tri}}^2 = 15/19$ ($u_{\mathrm{tri}} = 2\arcsin\sqrt{15/19} \approx 0.6965\pi$, $p_{\mathrm{loc}}(u_{\mathrm{tri}}) = 19/5 = 3.8$). For all $u \in (0, u_{\mathrm{tri}})$, the bifurcation is strictly subcritical ($c_4^{\mathrm{eff}}(u) > 0$), proving $p_{\mathrm{glob}}(u) < p_{\mathrm{loc}}(u)$ strictly even across the intermediate window $(u_*, u_{\mathrm{tri}})$ where the collapsed needle fails at $p_{\mathrm{loc}}(u)$ ($u_* \in [2.071124, 2.071125]$).
4. **Integrated Chord $p$-Energy $J_p(\Gamma)$ (all $d \ge 2$):**
   Exact $C^1$ local maximality threshold $p_{\mathrm{loc}}^{\mathrm{int}} = 2\sqrt{3} < p_{\mathrm{needle}}^{\mathrm{int}} \approx 3.572024$, with strict stabilization of all out-of-plane modes and all higher modes $k \ge 3$ on $(0, 2\sqrt{3}]$, and strictly negative Lyapunov-Schmidt effective quartic coefficient $(55651\sqrt{3} - 96711)/43983 \approx -0.007290 < 0$.

## Verification Layers

- **Layer 1 (Zero-float exact dyadic interval certification):** `python verify/verify_zero_float.py` (pure stdlib, AST `(0, 0, 0)`).
- **Layer 2 (50-digit `mpmath` cross-check):** `python verify/hp_check.py` (`HP_ALL_PASS`).
- **Layer 3 (Adversarial test suite):** `pytest -W error -v tests/test_all.py`.
- **Layer 4 (Lean 4.36.0 `Init`-only algebraic core):** `cd lean && lake build MeanChordIsoperimetry && lake env lean AuditAxioms.lean` (12 theorems, axioms subset `{propext, Quot.sound}`).
- **Layer 5 (Manuscript):** `paper/main.tex` and compiled `paper/main.pdf`.

## License

MIT License.
