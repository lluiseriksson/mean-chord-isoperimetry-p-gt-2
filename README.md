# Sharp Mean-Chord Isoperimetric Thresholds and Complete Refutation of Local Circular Stability for $p > 2$

Machine-checked companion repository for the resolution of the supercritical ($p > 2$) mean-chord isoperimetric problem of Exner, Harrell, and Loss (*Letters in Mathematical Physics* 75, 2006, 225 to 233; `arXiv:math-ph/0508060`).

## Main Results

1. **Exact Global Antipodal Resolution ($u = L/2$, all dimensions $d \ge 2$):**
   For every rectifiable closed loop $\Gamma \subset \mathbb{R}^d$ of length $L$, the antipodal chord $L^p$-mean satisfies $I(\Gamma, p, L/2) \le L^{1+p}/\pi^p$ for all $p \in (0, 3]$ with equality iff $\Gamma$ is a planar circle, and fails for all $p > 3$ via supercritical pitchfork bifurcation. Thus $p_{\mathrm{glob}}(L/2) = p_{\mathrm{loc}}(L/2) = 3$, yielding also the sharp $L^3$ moment inequality $\frac{1}{\pi}\int_0^\pi |g(s)|^3\,ds \le 1$ for anti-periodic loops with $|g'| \le 1$.
2. **Complete Refutation of Exner, Harrell, and Loss Theorem 5.1 (all $u \in (0, L/2]$, all $d \ge 2$):**
   Exact diagnosis of the vacuous-hypothesis obstruction ($\|\partial_s\Theta\|_{L^2} = \Omega(\sqrt{\gamma})$), complete spectral second variation in $\mathbb{R}^d$ (strict out-of-plane stability for all $p > 0$ and $d \ge 3$, strict mode dominance $p_k(u) > p_2(u) = 3/\sin^2(\pi u/L)$ for all $k \ge 3$), exact local threshold $p_{\mathrm{loc}}(u) = 3/\sin^2(\pi u/L)$, and explicit real-analytic closed unit-speed counterexamples $\Gamma_\varepsilon'(s) = i e^{i(s + \varepsilon\cos 2s)}$.
3. **Global vs. Local Symmetry-Breaking Phase Diagram:**
   Unique crossover arc length $u_* \in [2.071124, 2.071125]$ (for $L = 2\pi$, $p(u_*) \in [4.054837, 4.054840]$) separating first-order discontinuous global failure ($u < u_*$, where $p_{\mathrm{needle}}(u) < p_{\mathrm{loc}}(u)$) from continuous local bifurcation ($u > u_*$).
4. **Integrated Chord $p$-Energy $J_p(\Gamma)$ (all $d \ge 2$):**
   Exact local maximality threshold $p_{\mathrm{loc}}^{\mathrm{int}} = 2\sqrt{3} < p_{\mathrm{needle}}^{\mathrm{int}} \approx 3.572024$, with strict stabilization of all out-of-plane modes and all higher modes $k \ge 3$ on $(0, 2\sqrt{3}]$ and exact supercritical Landau coefficient $(9479\sqrt{3} - 18091)/8775 < 0$.

## Verification Layers

- **Layer 1 (Zero-float exact interval certification):** `python verify/verify_zero_float.py` (pure stdlib, AST `(0, 0, 0)`).
- **Layer 2 (50-digit `mpmath` cross-check):** `python verify/hp_check.py` (`HP_ALL_PASS`).
- **Layer 3 (Adversarial test suite):** `pytest -W error -v tests/test_all.py`.
- **Layer 4 (Lean 4.36.0 `Init`-only formalization):** `cd lean && lake build MeanChordIsoperimetry && lake env lean AuditAxioms.lean`.
- **Layer 5 (Manuscript):** `paper/main.tex` and compiled `paper/main.pdf`.

## License

MIT License.
