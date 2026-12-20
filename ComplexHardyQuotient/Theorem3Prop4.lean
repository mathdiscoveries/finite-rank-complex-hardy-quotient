/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ComplexHardyQuotient.Corollaries

set_option autoImplicit false

/-!
# Internal Theorem 3 and Proposition 4 (Paper Theorem 5, Proposition 11, and Proposition 6)

Self-contained pure-kernel proofs of:
- `T3` (`exists_rank_two_not_mem_closure_NA_of_open_extremePoints`, paper Theorem 5),
- `P4a` (`norm_explicitOpT0`, paper Proposition 11),
- `P4bc` (`infDist_explicitOpT0_NA_eq_one`, paper Proposition 6).
-/

@[expose] public section

namespace ComplexHardyQuotient

open MeasureTheory AddCircle Filter Topology Metric

/-! ### Internal Theorem 3 (Paper Theorem 5) -/

/-- T3 (internal Theorem 3; paper Theorem 5). Let `F` be a complex Banach space with `dim F ≥ 2`
such that the extreme points of `B_F` contain a nonempty relatively open subset of `S_F`. Then some
rank-two operator in `L(X, F)` is not a limit of operators in `NA(X, F)`. -/
theorem exists_rank_two_not_mem_closure_NA_of_open_extremePoints
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (hdim : 2 ≤ Module.rank ℂ F)
    (U : Set (Metric.sphere (0 : F) 1)) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_ext : ((↑) '' U : Set F) ⊆ Set.extremePoints ℝ (Metric.closedBall (0 : F) 1)) :
    ∃ T : HardyQuotient →L[ℂ] F,
      Module.rank ℂ (LinearMap.range T.toLinearMap) = 2 ∧
        T ∉ closure (NA HardyQuotient F) := by
  obtain ⟨y₀, hy₀_mem⟩ := hU_ne
  let y : F := y₀.1
  have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp y₀.2
  have hy_ne : y ≠ 0 := by intro h; rw [h, norm_zero] at hy_norm; exact zero_ne_one hy_norm
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀_mem
  -- Choose a unit vector `w ∈ F` linearly independent from `y`.
  have hw₀ : ∃ w₀ : F, w₀ ∉ Submodule.span ℂ ({y} : Set F) := by
    by_contra h
    push Not at h
    have htop : Submodule.span ℂ ({y} : Set F) = ⊤ := by
      rw [eq_top_iff]; intro v _; exact h v
    have hr1 : Module.rank ℂ F = 1 := by
      rw [← rank_top ℂ F, ← htop, rank_span_singleton_complex hy_ne]
    rw [hr1] at hdim
    exact absurd hdim (by norm_num)
  obtain ⟨w₀, hw₀_not⟩ := hw₀
  have hw₀_ne : w₀ ≠ 0 := fun h => hw₀_not (h ▸ Submodule.zero_mem _)
  have hw₀_norm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let w : F := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hw₀_norm_pos.le)]
    exact inv_mul_cancel₀ hw₀_norm_pos.ne'
  have hind_yw : ∀ a b : ℂ, a • y + b • w = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right hy_ne, rfl⟩
    · exfalso
      have hw_not : w ∉ Submodule.span ℂ ({y} : Set F) := by
        intro hmem
        have h1 : w₀ = ((‖w₀‖ : ℝ) : ℂ) • w := by
          simp only [w, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw₀_norm_pos.ne',
            Complex.ofReal_one, one_smul]
        rw [h1] at hw₀_not
        exact hw₀_not (Submodule.smul_mem _ _ hmem)
      have hw_eq : w = (-b⁻¹ * a) • y := by
        have h1 : b • w = -(a • y) := eq_neg_of_add_eq_zero_right hab
        calc w = b⁻¹ • (b • w) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          _ = b⁻¹ • (-(a • y)) := by rw [h1]
          _ = (-b⁻¹ * a) • y := by rw [smul_neg, smul_smul, ← neg_smul]; ring_nf
      rw [hw_eq] at hw_not
      exact hw_not (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y)))
  -- Define `δ = min (1/4) (ρ/8)`, `A x = funcA x • y`, and `T x = A x + (δ/2) * funcB x • w`.
  let δ : ℝ := min (1 / 4 : ℝ) (ρ / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_rho : δ ≤ ρ / 8 := min_le_right _ _
  let A : HardyQuotient →L[ℂ] F := funcA.smulRight y
  let T : HardyQuotient →L[ℂ] F := A + (((δ / 2 : ℝ) : ℂ) • funcB.smulRight w)
  have hA_norm : ‖A‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_funcA, hy_norm, one_mul]
  have hTu : T vecU = y := by
    simp [T, A, funcA_vecU, funcB_vecU]
  have hTv : T vecV = ((δ / 2 : ℝ) : ℂ) • w := by
    simp [T, A, funcA_vecV, funcB_vecV]
  have hδ2_ne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hrange_eq : LinearMap.range T.toLinearMap = Submodule.span ℂ ({y, w} : Set F) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change funcA x • y + ((δ / 2 : ℝ) : ℂ) • (funcB x • w) ∈ Submodule.span ℂ ({y, w} : Set F)
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert y {w})))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem y (Set.mem_singleton w)))))
    · rw [Submodule.span_le]
      rintro v (rfl | hv)
      · exact ⟨vecU, hTu⟩
      · rw [Set.mem_singleton_iff] at hv; subst hv
        refine ⟨((δ / 2 : ℝ) : ℂ)⁻¹ • vecV, ?_⟩
        change T (((δ / 2 : ℝ) : ℂ)⁻¹ • vecV) = w
        rw [map_smul, hTv, smul_smul, inv_mul_cancel₀ hδ2_ne, one_smul]
  have hrank_T : Module.rank ℂ (LinearMap.range T.toLinearMap) = 2 := by
    rw [hrange_eq]
    let e : (ℂ × ℂ) →ₗ[ℂ] Submodule.span ℂ ({y, w} : Set F) :=
      { toFun := fun p => ⟨p.1 • y + p.2 • w,
          Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert y {w})))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem y (Set.mem_singleton w))))⟩
        map_add' := fun p q => by apply Subtype.ext; simp [add_smul]; abel
        map_smul' := fun c p => by apply Subtype.ext; simp [smul_add, smul_smul] }
    have hbij : Function.Bijective e := by
      constructor
      · intro p q h
        have hsub : (p.1 - q.1) • y + (p.2 - q.2) • w = 0 := by
          have hv := congrArg Subtype.val h
          simp only [e, LinearMap.coe_mk, AddHom.coe_mk] at hv
          rw [sub_smul, sub_smul]
          calc p.1 • y - q.1 • y + (p.2 • w - q.2 • w)
              = (p.1 • y + p.2 • w) - (q.1 • y + q.2 • w) := by abel
            _ = 0 := sub_eq_zero.mpr hv
        obtain ⟨h1, h2⟩ := hind_yw _ _ hsub
        exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
      · rintro ⟨v, hv⟩
        rw [Submodule.mem_span_pair] at hv
        obtain ⟨a, b, rfl⟩ := hv
        exact ⟨(a, b), rfl⟩
    have hlift := (LinearEquiv.ofBijective e hbij).lift_rank_eq
    rw [rank_prod', Module.rank_self] at hlift
    simpa [one_add_one_eq_two, Cardinal.lift_id'] using hlift.symm
  -- Any `S ∈ NA(X, F)` with `‖S - T‖ < δ / 2` has rank `1`, contradicting rank-`≥ 2` openness.
  obtain ⟨r, hr_pos, hr_ball⟩ := exists_ball_rank_ge_two T (by rw [hrank_T])
  refine ⟨T, hrank_T, ?_⟩
  intro hmem
  obtain ⟨S, hS_mem, hS_dist⟩ :=
    Metric.mem_closure_iff.mp hmem (min (δ / 2) r) (lt_min (half_pos hδ_pos) hr_pos)
  rw [dist_comm, dist_eq_norm] at hS_dist
  have hS_r : ‖S - T‖ < r := lt_of_lt_of_le hS_dist (min_le_right _ _)
  have hS_d2 : ‖S - T‖ < δ / 2 := lt_of_lt_of_le hS_dist (min_le_left _ _)
  have hS_ge2 : 2 ≤ Module.rank ℂ (LinearMap.range S.toLinearMap) := hr_ball S hS_r
  have hTA : ‖T - A‖ ≤ δ / 2 := by
    have hsub : T - A = ((δ / 2 : ℝ) : ℂ) • funcB.smulRight w := by
      dsimp only [T]; abel
    rw [hsub, norm_smul_clm, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ_pos).le,
      ContinuousLinearMap.norm_smulRight_apply, norm_funcB, hw_norm, mul_one, mul_one]
  have hSA : ‖S - A‖ < δ := by
    calc ‖S - A‖ = ‖(S - T) + (T - A)‖ := by abel_nf
      _ ≤ ‖S - T‖ + ‖T - A‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := add_halves δ
  -- Estimate `‖S‖ > 1 - δ ≥ 3/4`.
  have hS_gt : 1 - δ < ‖S‖ := by
    have h1 : ‖A vecU‖ - ‖S vecU‖ ≤ ‖(S - A) vecU‖ := by
      have := norm_sub_norm_le (A vecU) (S vecU)
      rwa [norm_sub_rev] at this
    have h2 : ‖(S - A) vecU‖ < δ := by
      calc ‖(S - A) vecU‖ ≤ ‖S - A‖ * ‖vecU‖ := (S - A).le_opNorm vecU
        _ = ‖S - A‖ := by rw [norm_vecU, mul_one]
        _ < δ := hSA
    have hAu : ‖A vecU‖ = 1 := by simp [A, funcA_vecU, hy_norm]
    have hSu : ‖S vecU‖ ≤ ‖S‖ := by
      calc ‖S vecU‖ ≤ ‖S‖ * ‖vecU‖ := S.le_opNorm vecU
        _ = ‖S‖ := by rw [norm_vecU, mul_one]
    linarith
  have hS_pos : 0 < ‖S‖ := by linarith
  obtain ⟨x, hx_norm, hSx_norm⟩ := hS_mem
  have hSAx : ‖S x - A x‖ < δ := by
    calc ‖S x - A x‖ = ‖(S - A) x‖ := rfl
      _ ≤ ‖S - A‖ * ‖x‖ := (S - A).le_opNorm x
      _ = ‖S - A‖ := by rw [hx_norm, mul_one]
      _ < δ := hSA
  let α : ℂ := funcA x
  have hAx_norm : ‖A x‖ = ‖α‖ := by
    simp [A, α, norm_smul, hy_norm]
  have hα_pos : 0 < ‖α‖ := by
    have h1 : ‖S x‖ - ‖A x‖ ≤ ‖S x - A x‖ := norm_sub_norm_le (S x) (A x)
    linarith [hAx_norm, hSx_norm, hSAx, hS_gt, hδ_le_quarter]
  have hα_ne : α ≠ 0 := norm_pos_iff.mp hα_pos
  -- Rotate `S` by `ζ = ‖α‖ / α` (`‖ζ‖ = 1`) and rescale by `‖S‖⁻¹` so `S₁ x` lies in `U`.
  let ζ : ℂ := ((‖α‖ : ℝ) : ℂ) / α
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
    exact div_self hα_pos.ne'
  have hζ_mul : ζ * α = ((‖α‖ : ℝ) : ℂ) := div_mul_cancel₀ _ hα_ne
  let c : ℂ := ζ * ((‖S‖⁻¹ : ℝ) : ℂ)
  have hc_norm : ‖c‖ = ‖S‖⁻¹ := by
    simp [c, hζ_norm]
  have hc_ne : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc_norm
    exact (inv_pos.mpr hS_pos).ne' hc_norm.symm
  let S₁ : HardyQuotient →L[ℂ] F := c • S
  have hS₁_norm : ‖S₁‖ = 1 := by
    rw [show S₁ = c • S from rfl, norm_smul_clm, hc_norm, inv_mul_cancel₀ hS_pos.ne']
  have hS₁x_norm : ‖S₁ x‖ = 1 := by
    simp only [S₁, smul_apply, norm_smul, hc_norm, hSx_norm]
    exact inv_mul_cancel₀ hS_pos.ne'
  have hS₁x_close : dist (⟨S₁ x, by simp [hS₁x_norm]⟩ :
      Metric.sphere (0 : F) 1) y₀ < ρ := by
    change dist (S₁ x) y < ρ
    rw [dist_eq_norm]
    have hsplit : S₁ x - y =
        ((‖S‖⁻¹ : ℝ) : ℂ) • (ζ • (S x - A x) + (((‖α‖ - ‖S‖ : ℝ) : ℂ) • y)) := by
      have h1 : ζ • A x = ((‖α‖ : ℝ) : ℂ) • y := by
        change ζ • (α • y) = ((‖α‖ : ℝ) : ℂ) • y
        rw [smul_smul, hζ_mul]
      have h2 : S₁ x = ((‖S‖⁻¹ : ℝ) : ℂ) • (ζ • S x) := by
        simp only [S₁, c, smul_apply, mul_comm ζ, smul_smul]
      have h3 : ((‖S‖⁻¹ : ℝ) : ℂ) • (((‖S‖ : ℝ) : ℂ) • y) = y := by
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hS_pos.ne', Complex.ofReal_one, one_smul]
      calc S₁ x - y
          = ((‖S‖⁻¹ : ℝ) : ℂ) • (ζ • S x) - ((‖S‖⁻¹ : ℝ) : ℂ) • (((‖S‖ : ℝ) : ℂ) • y) := by
              rw [h2, h3]
        _ = ((‖S‖⁻¹ : ℝ) : ℂ) • (ζ • S x - ((‖S‖ : ℝ) : ℂ) • y) := (smul_sub _ _ _).symm
        _ = ((‖S‖⁻¹ : ℝ) : ℂ) • (ζ • (S x - A x) + (((‖α‖ - ‖S‖ : ℝ) : ℂ) • y)) := by
              congr 1
              rw [smul_sub, h1, Complex.ofReal_sub, sub_smul]
              abel
    have hdiff_le : |‖α‖ - ‖S‖| < δ := by
      rw [← hAx_norm, ← hSx_norm]
      exact (abs_norm_sub_norm_le (A x) (S x)).trans_lt (by rwa [norm_sub_rev])
    have hinner : ‖ζ • (S x - A x) + (((‖α‖ - ‖S‖ : ℝ) : ℂ) • y)‖ < 2 * δ := by
      calc ‖ζ • (S x - A x) + (((‖α‖ - ‖S‖ : ℝ) : ℂ) • y)‖
          ≤ ‖ζ • (S x - A x)‖ + ‖(((‖α‖ - ‖S‖ : ℝ) : ℂ) • y)‖ := norm_add_le _ _
        _ = ‖S x - A x‖ + |‖α‖ - ‖S‖| := by
            rw [norm_smul, hζ_norm, one_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              hy_norm, mul_one]
        _ < δ + δ := add_lt_add hSAx hdiff_le
        _ = 2 * δ := by ring
    rw [hsplit, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    have hS_half : (1 / 2 : ℝ) < ‖S‖ := by linarith
    calc ‖S‖⁻¹ * ‖ζ • (S x - A x) + (((‖α‖ - ‖S‖ : ℝ) : ℂ) • y)‖
        < ‖S‖⁻¹ * (2 * δ) := mul_lt_mul_of_pos_left hinner (inv_pos.mpr hS_pos)
      _ ≤ 2 * (2 * δ) := by
          have hinv : ‖S‖⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ hS_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          exact mul_le_mul_of_nonneg_right hinv (by positivity)
      _ < ρ := by linarith
  have hS₁x_ext : S₁ x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : F) 1) :=
    hU_ext ⟨⟨S₁ x, by simp [hS₁x_norm]⟩,
      hρ_ball hS₁x_close, rfl⟩
  have hr1 : Module.rank ℂ (LinearMap.range S₁.toLinearMap) = 1 :=
    rank_eq_one_of_attainsNorm_extremePoint S₁ hS₁_norm hx_norm hS₁x_norm hS₁x_ext
  have hrange_S : LinearMap.range S.toLinearMap = LinearMap.range S₁.toLinearMap := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨c⁻¹ • z, ?_⟩
      change S₁ (c⁻¹ • z) = S z
      simp [S₁, map_smul, smul_smul, inv_mul_cancel₀ hc_ne]
    · rintro ⟨z, rfl⟩
      refine ⟨c • z, ?_⟩
      change S (c • z) = S₁ z
      simp [S₁, map_smul]
  rw [hrange_S, hr1] at hS_ge2
  exact absurd hS_ge2 (by norm_num)

/-! ### Internal Proposition 4 (Paper Propositions 11 and 6): exact norm and exact distance to `NA(X, ℓ₂²(ℂ))` -/

/-- P4a (internal Proposition 4; paper Proposition 11, norm). The explicit operator
`T₀(Q g) = (∫ g dm, ∫ z g dm)` has operator norm `‖T₀‖ = √2`. -/
theorem norm_explicitOpT0
    (T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hT₀ : IsExplicitOpT0 T₀) :
    ‖T₀‖ = Real.sqrt 2 := by
  rw [eq_explicitOpT0_of_isExplicitOpT0 hT₀]
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) _
  · -- Lower bound via the Fejér kernels `x_N = Q K_N`: `‖T₀ x_N‖₂ = √(1 + (1 - 1/N)²) → √2`.
    have hlow : ∀ N : ℕ, 2 ≤ N →
        Real.sqrt (1 + (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2) ≤ ‖explicitOpT0‖ := by
      intro N hN2
      have hN : 0 < N := by omega
      let kLp : L1Circle := ContinuousMap.toLp 1 circleMeasure ℂ (fejerKernel N)
      let xN : HardyQuotient := quotientMap kLp
      have hxN_le : ‖xN‖ ≤ 1 := by
        calc ‖xN‖ ≤ ‖kLp‖ := Submodule.Quotient.norm_mk_le H1Zero kLp
          _ = ∫ t : CircleT, ‖fejerKernel N t‖ ∂circleMeasure := by
              rw [L1.norm_eq_integral_norm]
              refine integral_congr_ae ?_
              filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerKernel N)]
                with t ht
              dsimp only [kLp]; rw [ht]
          _ = 1 := integral_norm_fejerKernel hN
      have hA : funcA xN = 1 := by
        rw [funcA_quotientMap]
        have hae : (kLp : CircleT → ℂ) =ᵐ[circleMeasure] fejerKernel N :=
          ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerKernel N)
        rw [integral_congr_ae hae, integral_fejerKernel hN]
      have hB : funcB xN = Complex.ofReal (((N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
        have hfc : funcB xN = fourierCoeff (T := (1 : ℝ)) (fejerKernel N) (-1) := by
          change fourierCoeff (T := (1 : ℝ)) (kLp : CircleT → ℂ) (-1) = _
          exact congrFun (fourierCoeff_congr_ae
            (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerKernel N))) (-1)
        rw [hfc]
        have hsum_fc : fourierCoeff (T := (1 : ℝ)) (fejerKernel N) (-1) =
            ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
              fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (fourier (T := (1 : ℝ)) k) (-1) := by
          simp only [fourierCoeff, fejerKernel_apply, smul_eq_mul, Finset.mul_sum]
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hpull : (fun t => fourier (T := (1 : ℝ)) (-(-1 : ℤ)) t *
                (fejerWeight N k * fourier (T := (1 : ℝ)) k t)) =
                fun t => fejerWeight N k *
                  (fourier (T := (1 : ℝ)) (-(-1 : ℤ)) t * fourier (T := (1 : ℝ)) k t) := by
              ext t; ring
            rw [hpull, integral_const_mul]
          · intro k _
            exact (Continuous.mul (fourier (T := (1 : ℝ)) (-(-1 : ℤ))).continuous
              (Continuous.mul continuous_const (fourier (T := (1 : ℝ)) k).continuous)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [hsum_fc]
        have hmem : (-1 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
          simp only [Finset.mem_Ioo]; omega
        rw [Finset.sum_eq_single (-1 : ℤ)]
        · rw [fourierCoeff_fourier_one]
          have h1lt : (1 : ℕ) < N := by omega
          simp [fejerWeight, h1lt]
        · intro k _ hkm
          rw [fourierCoeff_fourier_one]
          simp [hkm]
        · intro h; exact absurd hmem h
      have hT0_norm : ‖explicitOpT0 xN‖ =
          Real.sqrt (1 + (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        simp only [explicitOpT0, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          hA, hB, norm_one, one_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ))]
      calc Real.sqrt (1 + (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2)
          = ‖explicitOpT0 xN‖ := hT0_norm.symm
        _ ≤ ‖explicitOpT0‖ * ‖xN‖ := explicitOpT0.le_opNorm xN
        _ ≤ ‖explicitOpT0‖ * 1 :=
            mul_le_mul_of_nonneg_left hxN_le (ContinuousLinearMap.opNorm_nonneg explicitOpT0)
        _ = ‖explicitOpT0‖ := mul_one _
    have htend : Tendsto (fun N : ℕ => Real.sqrt (1 + (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2))
        atTop (𝓝 (Real.sqrt 2)) := by
      have hrat : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - (1 : ℝ) / (N : ℝ)) atTop (𝓝 ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hN, sub_div, div_self hN0, Nat.cast_one]
      have hsq : Tendsto (fun N : ℕ => 1 + (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2) atTop (𝓝 (2 : ℝ)) := by
        have := tendsto_const_nhds (x := (1 : ℝ)) |>.add (hrat.pow 2)
        norm_num at this
        exact this
      exact (Real.continuous_sqrt.tendsto 2).comp hsq
    exact le_of_tendsto htend (by filter_upwards [eventually_ge_atTop 2] with N hN; exact hlow N hN)

/-- P4bc (internal Proposition 4; paper Proposition 6, exact distance). The operator-norm distance
from `T₀(Q g) = (∫ g dm, ∫ z g dm)` to `NA(X, ℓ₂²(ℂ))` is exactly `1`. -/
theorem infDist_explicitOpT0_NA_eq_one
    (T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hT₀ : IsExplicitOpT0 T₀) :
    Metric.infDist T₀ (NA HardyQuotient (EuclideanSpace ℂ (Fin 2))) = 1 := by
  rw [eq_explicitOpT0_of_isExplicitOpT0 hT₀]
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(0 : ℂ), 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₁, Fin.sum_univ_two]
  let S₁ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2) := funcA.smulRight e₀
  have hS₁_norm : ‖S₁‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_funcA, he₀_norm, one_mul]
  have hS₁_mem : S₁ ∈ NA HardyQuotient (EuclideanSpace ℂ (Fin 2)) := by
    refine ⟨vecU, norm_vecU, ?_⟩
    simp [S₁, funcA_vecU, he₀_norm, hS₁_norm]
  have hdiff_eq : explicitOpT0 - S₁ = funcB.smulRight e₁ := by
    refine ContinuousLinearMap.ext fun x => ?_
    ext i
    fin_cases i <;> simp [explicitOpT0, S₁, e₀, e₁]
  have hdist_S₁ : dist explicitOpT0 S₁ = 1 := by
    rw [dist_eq_norm explicitOpT0 S₁, hdiff_eq, ContinuousLinearMap.norm_smulRight_apply, norm_funcB,
      he₁_norm, one_mul]
  apply le_antisymm
  · calc Metric.infDist explicitOpT0 (NA HardyQuotient (EuclideanSpace ℂ (Fin 2)))
        ≤ dist explicitOpT0 S₁ := Metric.infDist_le_dist_of_mem hS₁_mem
      _ = 1 := hdist_S₁
  · rw [Metric.le_infDist ⟨S₁, hS₁_mem⟩]
    intro S hS_mem
    have : StrictConvexSpace ℝ (EuclideanSpace ℂ (Fin 2)) := not_hasPropertyB_euclideanTwo.1
    have hrank_le1 : Module.rank ℂ (LinearMap.range S.toLinearMap) ≤ 1 :=
      rank_le_one_of_mem_NA_strictConvex S hS_mem
    -- `S vecU` and `S vecV` are linearly dependent, so pick `(α, β) ≠ (0, 0)` with `α • S u + β • S v = 0`.
    have hdep : ∃ α β : ℂ, ¬ (α = 0 ∧ β = 0) ∧ α • S vecU + β • S vecV = 0 := by
      by_contra h
      push Not at h
      have hge2 : 2 ≤ Module.rank ℂ (LinearMap.range S.toLinearMap) :=
        two_le_rank_of_two_linIndep (y₁ := ⟨S vecU, ⟨vecU, rfl⟩⟩) (y₂ := ⟨S vecV, ⟨vecV, rfl⟩⟩)
          fun α β hab => by
            by_contra hne
            exact h α β (fun hα hβ => hne ⟨hα, hβ⟩) (congrArg Subtype.val hab)
      have h21 : (2 : Cardinal) ≤ 1 := le_trans hge2 hrank_le1
      exact absurd h21 (by norm_num)
    obtain ⟨α, β, hne, hzero⟩ := hdep
    let s : ℝ := Real.sqrt (‖α‖ ^ 2 + ‖β‖ ^ 2)
    have hs2_pos : 0 < ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have hα0 : α = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖β‖, norm_nonneg α])
      have hβ0 : β = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖β‖, norm_nonneg β])
      exact hne ⟨hα0, hβ0⟩
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2_pos
    let a : ℂ := ((s⁻¹ : ℝ) : ℂ) * α
    let b : ℂ := ((s⁻¹ : ℝ) : ℂ) * β
    have hab_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      simp only [a, b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        mul_pow, ← mul_add]
      rw [inv_pow, Real.sq_sqrt hs2_pos.le, inv_mul_cancel₀ hs2_pos.ne']
    let x : HardyQuotient := a • vecU + b • vecV
    have hSx : S x = 0 := by
      have h1 : S x = ((s⁻¹ : ℝ) : ℂ) • (α • S vecU + β • S vecV) := by
        simp only [x, a, b, map_add, map_smul, smul_add, smul_smul]
      rw [h1, hzero, smul_zero]
    have hT0x_norm : ‖explicitOpT0 x‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have h0 : (explicitOpT0 x) 0 = a := by
        simp [explicitOpT0, x, funcA_vecU, funcA_vecV]
      have h1 : (explicitOpT0 x) 1 = b := by
        simp [explicitOpT0, x, funcB_vecU, funcB_vecV]
      simp [Fin.sum_univ_two, h0, h1, hab_sq]
    have hx_le : ‖x‖ ≤ 1 := by
      let g : L1Circle := a • fourierLp1 1 0 + b • fourierLp1 1 (-1)
      let g2 : Lp ℂ 2 circleMeasure := a • fourierLp1 2 0 + b • fourierLp1 2 (-1)
      have hxg : quotientMap g = x := by
        simp [g, x, vecU, vecV, map_add, map_smul]
      have hL1_le_L2 : ‖g‖ ≤ ‖g2‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have hae : (g : CircleT → ℂ) =ᵐ[circleMeasure] (g2 : CircleT → ℂ) := by
          filter_upwards [Lp.coeFn_add (a • fourierLp1 1 0) (b • fourierLp1 1 (-1)),
            Lp.coeFn_add (a • fourierLp1 2 0) (b • fourierLp1 2 (-1)),
            Lp.coeFn_smul a (fourierLp1 1 0), Lp.coeFn_smul b (fourierLp1 1 (-1)),
            Lp.coeFn_smul a (fourierLp1 2 0), Lp.coeFn_smul b (fourierLp1 2 (-1)),
            fourierLp1_coeFn 1 0, fourierLp1_coeFn 1 (-1),
            fourierLp1_coeFn 2 0, fourierLp1_coeFn 2 (-1)] with t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          dsimp only [g, g2] at h1 h2 ⊢
          rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, h5, h6, Pi.smul_apply, Pi.smul_apply,
            Pi.smul_apply, Pi.smul_apply, h7, h8, h9, h10]
        rw [eLpNorm_congr_ae hae]
        have hle := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num) (f := (g2 : CircleT → ℂ)) (μ := circleMeasure)
        have hne : eLpNorm (g2 : CircleT → ℂ) 2 circleMeasure ≠ ⊤ := Lp.eLpNorm_ne_top g2
        exact ENNReal.toReal_mono hne hle
      have hg2_norm : ‖g2‖ = 1 := by
        have hsq : ((‖g2‖ ^ 2 : ℝ) : ℂ) = 1 := by
          have hinner : ((‖g2‖ ^ 2 : ℝ) : ℂ) = inner ℂ g2 g2 := by simp
          rw [hinner]
          have horth := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))
          have h00 : inner ℂ (fourierLp1 2 0) (fourierLp1 2 0) = 1 := by
            simpa using horth 0 0
          have h11 : inner ℂ (fourierLp1 2 (-1)) (fourierLp1 2 (-1)) = 1 := by
            simpa using horth (-1) (-1)
          have h01 : inner ℂ (fourierLp1 2 0) (fourierLp1 2 (-1)) = 0 := by
            simpa using horth 0 (-1)
          have h10 : inner ℂ (fourierLp1 2 (-1)) (fourierLp1 2 0) = 0 := by
            simpa using horth (-1) 0
          simp only [g2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            h00, h11, h01, h10, mul_one, mul_zero, add_zero, zero_add]
          rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, hab_sq, Complex.ofReal_one]
        have hsqR : ‖g2‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsq)
        nlinarith [norm_nonneg g2]
      calc ‖x‖ = ‖quotientMap g‖ := by rw [hxg]
        _ ≤ ‖g‖ := Submodule.Quotient.norm_mk_le H1Zero g
        _ ≤ ‖g2‖ := hL1_le_L2
        _ = 1 := hg2_norm
    calc (1 : ℝ) = ‖explicitOpT0 x‖ := hT0x_norm.symm
      _ = ‖(explicitOpT0 - S) x‖ := by simp [hSx]
      _ ≤ ‖explicitOpT0 - S‖ * ‖x‖ := (explicitOpT0 - S).le_opNorm x
      _ ≤ ‖explicitOpT0 - S‖ * 1 :=
          mul_le_mul_of_nonneg_left hx_le (ContinuousLinearMap.opNorm_nonneg (explicitOpT0 - S))
      _ = dist explicitOpT0 S := by rw [mul_one, dist_eq_norm explicitOpT0 S]

end ComplexHardyQuotient
