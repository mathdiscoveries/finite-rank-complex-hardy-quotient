# `ComplexHardyQuotient` Library Modules

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization (complex scalars only) proving that every norm-one complex-linear operator $T : L^1(\mathbb{T})/H^1_0 \to F$ attaining its norm at an extreme point of $B_F$ has rank one, together with its strictly convex corollaries, open-extreme-points theorem, dual identification, and exact norm/distance for $T_0$ (module names use internal library labels `Theorem1`, `Corollaries` [internal Corollary 2], and `Theorem3Prop4` [internal Theorem 3 and Proposition 4]; paper-aligned numbers are noted below).

## Module Architecture (7 Core Modules + Audit Modules)

- `Defs.lean`: Pure term-mode specification definitions (`CircleT`, `circleMeasure`, `L1Circle`, `LInftyCircle`, `fourierSubmodule`, `H1Zero`, `HInfty`, `HardyQuotient`, `quotientMap`, `AttainsNorm`, `NA`, `HasPropertyB`, `IsExplicitOpT0`).
- `Fejer.lean`: Fourier character algebra, `fourierCoeffCLM`, closedness of `H1Zero`, completeness and nontriviality of `HardyQuotient`, quotient lifting, functionals `funcA`/`funcB`, basis cosets `vecU`/`vecV`, explicit operator `explicitOpT0`, and Fejér kernel $L^1$ approximation.
- `Dual.lean`: Constructive isometric dual identification $X^* \cong H^\infty$ via Fejér kernels and the $L^2(\mathbb{T})$ Fourier basis, proving `dual_isometry_HInfty_and_explicitOpT0` (paper Proposition 7).
- `L1Attainment.lean`: Closed analytic subalgebra `AnalyticC`, Blaschke and $\exp(\frac{1}{2}\log(1 - wz))$ polynomial factorization, $L^2$ product Fourier coefficients, Tychonoff compactness extraction, and proximinality (`exists_minimal_L1_rep`).
- `Theorem1.lean`: Density of $Q(\{g \in L^1 : g = 0 \text{ a.e. outside } E\})$ via $H_{N,s} = 1 - \exp(s P_N) \in H^1_0$ and strong induction on Fourier modes, proving `rank_eq_one_of_attainsNorm_extremePoint` (paper Theorem 1).
- `Corollaries.lean`: Openness of rank $\ge 2$ operators, strict convexity of $\ell_p^n(\mathbb{C})$ for $1 < p < \infty$, and all six parts of internal Corollary 2: `rank_le_one_of_mem_NA_strictConvex` (paper Corollary 2), `not_mem_closure_NA_of_finite_rank_ge_two` (paper Corollary 3), `not_hasPropertyB_strictConvex` (paper Corollary 4), `not_dense_NA_strictConvex` (paper Corollary 8), `not_hasPropertyB_piLp` (paper Corollary 9), and `not_hasPropertyB_euclideanTwo` (paper Corollary 10).
- `Theorem3Prop4.lean`: Internal Theorem 3 (`exists_rank_two_not_mem_closure_NA_of_open_extremePoints`, paper Theorem 5: open-extreme-points rank-two non-approximability) and internal Proposition 4 (`norm_explicitOpT0`, paper Proposition 11: exact norm $\sqrt{2}$; `infDist_explicitOpT0_NA_eq_one`, paper Proposition 6: exact distance $1$ for $T_0$).
- `Verify.lean`: `#print axioms` audit across all 11 compared theorems and 104 supporting public lemmas (`115` declarations total).
- `Sanity.lean`: 9 canonical hypothesis-satisfiability witnesses plus 16 affirmative and negative calibration tests (including the Lindenstrauss 1963 Prop. 4 $c_0$ negative calibration test for `HasPropertyB`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
