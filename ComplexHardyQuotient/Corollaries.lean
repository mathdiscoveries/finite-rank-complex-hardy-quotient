/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ComplexHardyQuotient.Theorem1
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

/-!
# Strictly Convex Targets, Closure Exclusion, Property B, and `ℓ_p^n(ℂ)` (Internal Corollary 2; Paper Corollaries 2–4 and 8–10)

Self-contained pure-kernel proofs of `C2a`, `C2b`, `C2c`, `C2d`, `C2e`, and `C2e'`,
plus the reusable rank-`≥ 2` openness lemma `exists_ball_rank_ge_two`.
-/

@[expose] public section

namespace ComplexHardyQuotient

open MeasureTheory AddCircle Filter Topology Metric

/-! ### Linear-algebra and rank-openness helpers -/

lemma exists_two_linIndep_of_two_le_rank {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hdim : 2 ≤ Module.rank ℂ V) :
    ∃ y₁ y₂ : V, ∀ a b : ℂ, a • y₁ + b • y₂ = 0 → a = 0 ∧ b = 0 := by
  have hy₁ : ∃ y₁ : V, y₁ ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton V := ⟨fun u v => by rw [h u, h v]⟩
    have h0 : Module.rank ℂ V = 0 := rank_subsingleton' ℂ V
    rw [h0] at hdim
    exact absurd hdim (by norm_num)
  obtain ⟨y₁, hy₁_ne⟩ := hy₁
  have hy₂ : ∃ y₂ : V, y₂ ∉ Submodule.span ℂ ({y₁} : Set V) := by
    by_contra h
    push Not at h
    have htop : Submodule.span ℂ ({y₁} : Set V) = ⊤ := by
      rw [eq_top_iff]; intro v _; exact h v
    have hr1 : Module.rank ℂ V = 1 := by
      rw [← rank_top ℂ V, ← htop, rank_span_singleton_complex hy₁_ne]
    rw [hr1] at hdim
    exact absurd hdim (by norm_num)
  obtain ⟨y₂, hy₂_not⟩ := hy₂
  refine ⟨y₁, y₂, fun a b hab => ?_⟩
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hy₁_ne, rfl⟩
  · exfalso
    have hy2_eq : y₂ = (-b⁻¹ * a) • y₁ := by
      have h1 : b • y₂ = -(a • y₁) := eq_neg_of_add_eq_zero_right hab
      calc y₂ = b⁻¹ • (b • y₂) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = b⁻¹ • (-(a • y₁)) := by rw [h1]
        _ = (-b⁻¹ * a) • y₁ := by rw [smul_neg, smul_smul, ← neg_smul]; ring_nf
    rw [hy2_eq] at hy₂_not
    exact hy₂_not (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y₁)))

lemma two_le_rank_of_two_linIndep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {y₁ y₂ : V} (hind : ∀ a b : ℂ, a • y₁ + b • y₂ = 0 → a = 0 ∧ b = 0) :
    2 ≤ Module.rank ℂ V := by
  let f : (ℂ × ℂ) →ₗ[ℂ] V :=
    { toFun := fun p => p.1 • y₁ + p.2 • y₂
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun c p => by simp [smul_add, smul_smul] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, b⟩ hab
    have h := hind a b hab
    exact Prod.ext h.1 h.2
  have hle := LinearMap.lift_rank_le_of_injective f hinj
  rw [rank_prod', Module.rank_self] at hle
  simpa [one_add_one_eq_two] using hle

/-- Any operator `T : X → F` of rank `≥ 2` has an open operator-norm ball consisting solely of
operators of rank `≥ 2`. -/
lemma exists_ball_rank_ge_two
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : HardyQuotient →L[ℂ] F)
    (hrank : 2 ≤ Module.rank ℂ (LinearMap.range T.toLinearMap)) :
    ∃ r > 0, ∀ S : HardyQuotient →L[ℂ] F, ‖S - T‖ < r →
      2 ≤ Module.rank ℂ (LinearMap.range S.toLinearMap) := by
  obtain ⟨⟨y₁, ⟨x₁, hx₁⟩⟩, ⟨y₂, ⟨x₂, hx₂⟩⟩, hind⟩ := exists_two_linIndep_of_two_le_rank hrank
  have hindF : ∀ a b : ℂ, a • T x₁ + b • T x₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    apply hind a b
    apply Subtype.ext
    change a • y₁ + b • y₂ = 0
    rw [← hx₁, ← hx₂]
    exact hab
  let K : Set (ℂ × ℂ) := {p | ‖p.1‖ + ‖p.2‖ = 1}
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K :=
      isClosed_eq ((continuous_fst.norm).add continuous_snd.norm) continuous_const
    have hsub : K ⊆ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 := by
      rintro ⟨a, b⟩ hab
      simp only [K, Set.mem_ofPred_eq] at hab
      simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
      exact ⟨by linarith [norm_nonneg b], by linarith [norm_nonneg a]⟩
    exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      hclosed hsub
  have hK_ne : K.Nonempty := ⟨(1, 0), by simp [K]⟩
  let φ : ℂ × ℂ → ℝ := fun p => ‖p.1 • T x₁ + p.2 • T x₂‖
  have hφ_cont : Continuous φ :=
    ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)).norm
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_compact.exists_isMinOn hK_ne hφ_cont.continuousOn
  have hc_pos : 0 < φ p₀ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro h0
    have hvec0 : p₀.1 • T x₁ + p₀.2 • T x₂ = 0 := norm_eq_zero.mp h0.symm
    obtain ⟨ha0, hb0⟩ := hindF p₀.1 p₀.2 hvec0
    simp only [K, Set.mem_ofPred_eq, ha0, hb0, norm_zero, add_zero] at hp₀_mem
    exact zero_ne_one hp₀_mem
  let M : ℝ := max ‖x₁‖ ‖x₂‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨φ p₀ / (2 * M), by positivity, fun S hS => ?_⟩
  have hindS : ∀ a b : ℂ, a • S x₁ + b • S x₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_contra hne
    have hs_pos : 0 < ‖a‖ + ‖b‖ := by
      by_contra hle
      push Not at hle
      have ha : a = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg b])
      have hb : b = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg a])
      exact hne ⟨ha, hb⟩
    let s : ℝ := ‖a‖ + ‖b‖
    let p : ℂ × ℂ := ((s⁻¹ : ℝ) • a, (s⁻¹ : ℝ) • b)
    have hp_mem : p ∈ K := by
      change ‖(s⁻¹ : ℝ) • a‖ + ‖(s⁻¹ : ℝ) • b‖ = 1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), ← mul_add]
      exact inv_mul_cancel₀ hs_pos.ne'
    have hp_S0 : p.1 • S x₁ + p.2 • S x₂ = 0 := by
      have h1 : p.1 • S x₁ + p.2 • S x₂ = (s⁻¹ : ℝ) • (a • S x₁ + b • S x₂) := by
        simp only [p, smul_add]
        rw [smul_assoc, smul_assoc]
      rw [h1, hab, smul_zero]
    have hTx_eq : p.1 • T x₁ + p.2 • T x₂ = -(S - T) (p.1 • x₁ + p.2 • x₂) := by
      have h1 : (S - T) (p.1 • x₁ + p.2 • x₂) =
          (p.1 • S x₁ + p.2 • S x₂) - (p.1 • T x₁ + p.2 • T x₂) := by
        simp only [sub_apply, map_add, map_smul, smul_sub]; abel
      rw [h1, hp_S0, zero_sub, neg_neg]
    have hnorm_comb : ‖p.1 • x₁ + p.2 • x₂‖ ≤ M := by
      calc ‖p.1 • x₁ + p.2 • x₂‖
          ≤ ‖p.1 • x₁‖ + ‖p.2 • x₂‖ := norm_add_le _ _
        _ = ‖p.1‖ * ‖x₁‖ + ‖p.2‖ * ‖x₂‖ := by rw [norm_smul p.1 x₁, norm_smul p.2 x₂]
        _ ≤ ‖p.1‖ * max ‖x₁‖ ‖x₂‖ + ‖p.2‖ * max ‖x₁‖ ‖x₂‖ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = (‖p.1‖ + ‖p.2‖) * max ‖x₁‖ ‖x₂‖ := by ring
        _ = max ‖x₁‖ ‖x₂‖ := by rw [hp_mem, one_mul]
        _ ≤ M := by linarith
    have hcontra : φ p₀ ≤ φ p₀ / 2 := by
      calc φ p₀ ≤ φ p := hp₀_min hp_mem
        _ = ‖(S - T) (p.1 • x₁ + p.2 • x₂)‖ := by dsimp only [φ]; rw [hTx_eq, norm_neg]
        _ ≤ ‖S - T‖ * ‖p.1 • x₁ + p.2 • x₂‖ := (S - T).le_opNorm _
        _ ≤ (φ p₀ / (2 * M)) * M := by
            exact mul_le_mul hS.le hnorm_comb (norm_nonneg _) (by positivity)
        _ = φ p₀ / 2 := by
            have hM_ne : M ≠ 0 := hM_pos.ne'
            field_simp [hM_ne]
    linarith
  refine two_le_rank_of_two_linIndep (y₁ := ⟨S x₁, ⟨x₁, rfl⟩⟩) (y₂ := ⟨S x₂, ⟨x₂, rfl⟩⟩) ?_
  intro a b hab
  exact hindS a b (congrArg Subtype.val hab)

/-! ### Internal Corollary 2a–2d (Paper Corollaries 2–4 and 8) -/

lemma norm_smul_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : ℂ) (T : HardyQuotient →L[ℂ] F) : ‖c • T‖ = ‖c‖ * ‖T‖ := by
  by_cases hc : c = 0
  · simp [hc, ContinuousLinearMap.opNorm_zero]
  · apply le_antisymm (ContinuousLinearMap.opNorm_smul_le c T)
    have h1 : ‖T‖ ≤ ‖c⁻¹‖ * ‖c • T‖ := by
      simpa [smul_smul, inv_mul_cancel₀ hc] using ContinuousLinearMap.opNorm_smul_le c⁻¹ (c • T)
    have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have h2 := mul_le_mul_of_nonneg_left h1 hcp.le
    rw [← mul_assoc, norm_inv, mul_inv_cancel₀ hcp.ne', one_mul] at h2
    exact h2

/-- C2a (internal Corollary 2; paper Corollary 2, rank bound). For every strictly convex complex
Banach space `F`, every operator in `NA(X, F)` has rank at most one. -/
theorem rank_le_one_of_mem_NA_strictConvex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [StrictConvexSpace ℝ F]
    (T : HardyQuotient →L[ℂ] F) (hT : T ∈ NA HardyQuotient F) :
    Module.rank ℂ (LinearMap.range T.toLinearMap) ≤ 1 := by
  by_cases hT0 : T = 0
  · subst hT0
    have hbot : LinearMap.range (0 : HardyQuotient →L[ℂ] F).toLinearMap = ⊥ := by
      ext y; simp
    rw [hbot, rank_bot]
    exact zero_le_one
  · have hnorm_pos : 0 < ‖T‖ := by
      have hz : ∃ z : HardyQuotient, T z ≠ 0 := by
        by_contra h
        push Not at h
        exact hT0 (ContinuousLinearMap.ext h)
      obtain ⟨z, hz⟩ := hz
      have hTz_pos : 0 < ‖T z‖ := norm_pos_iff.mpr hz
      have hle : ‖T z‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
      by_contra h0
      push Not at h0
      have hTeq0 : ‖T‖ = 0 := le_antisymm h0 (norm_nonneg T)
      rw [hTeq0, zero_mul] at hle
      linarith
    obtain ⟨x, hx, hTx⟩ := hT
    let c : ℂ := ((‖T‖⁻¹ : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hnorm_pos.ne')
    let T₁ : HardyQuotient →L[ℂ] F := c • T
    have hT₁_norm : ‖T₁‖ = 1 := by
      rw [show T₁ = c • T from rfl, norm_smul_clm]
      simp only [c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    have hT₁x_norm : ‖T₁ x‖ = 1 := by
      simp only [T₁, smul_apply, norm_smul, c, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), hTx]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    have : Nontrivial F := ⟨⟨T₁ x, 0, fun h => by rw [h, norm_zero] at hT₁x_norm; exact zero_ne_one hT₁x_norm⟩⟩
    have hext : T₁ x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : F) 1) := by
      have hsub := (strictConvex_closedBall ℝ (0 : F) 1).sdiff_interior_subset_extremePoints
      refine hsub ⟨?_, ?_⟩
      · simp [Metric.mem_closedBall, dist_zero_right, hT₁x_norm]
      · rw [interior_closedBall (0 : F) one_ne_zero, Metric.mem_ball, dist_zero_right, hT₁x_norm]
        exact lt_irrefl 1
    have hr1 : Module.rank ℂ (LinearMap.range T₁.toLinearMap) = 1 :=
      rank_eq_one_of_attainsNorm_extremePoint T₁ hT₁_norm hx hT₁x_norm hext
    have hrange_eq : LinearMap.range T.toLinearMap = LinearMap.range T₁.toLinearMap := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨c⁻¹ • z, ?_⟩
        change T₁ (c⁻¹ • z) = T z
        simp [T₁, map_smul, smul_smul, inv_mul_cancel₀ hc_ne]
      · rintro ⟨z, rfl⟩
        refine ⟨c • z, ?_⟩
        change T (c • z) = T₁ z
        simp [T₁, map_smul]
    rw [hrange_eq, hr1]

/-- C2c (internal Corollary 2; paper Corollary 3, exclusion of finite rank ≥ 2 from closure).
For every strictly convex complex Banach space `F`, no operator of finite rank `≥ 2` in `L(X, F)`
lies in the norm closure of `NA(X, F)`. -/
theorem not_mem_closure_NA_of_finite_rank_ge_two
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [StrictConvexSpace ℝ F] (T : HardyQuotient →L[ℂ] F)
    (_hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (hrank : 2 ≤ Module.rank ℂ (LinearMap.range T.toLinearMap)) :
    T ∉ closure (NA HardyQuotient F) := by
  obtain ⟨r, hr_pos, hr_ball⟩ := exists_ball_rank_ge_two T hrank
  intro hmem
  obtain ⟨S, hS_mem, hS_dist⟩ := Metric.mem_closure_iff.mp hmem r hr_pos
  rw [dist_comm, dist_eq_norm] at hS_dist
  have hge2 : 2 ≤ Module.rank ℂ (LinearMap.range S.toLinearMap) := hr_ball S hS_dist
  have hle1 : Module.rank ℂ (LinearMap.range S.toLinearMap) ≤ 1 :=
    rank_le_one_of_mem_NA_strictConvex S hS_mem
  have h21 : (2 : Cardinal) ≤ 1 := le_trans hge2 hle1
  exact absurd h21 (by norm_num)

/-- C2b (internal Corollary 2; paper Corollary 8, failure of density). For every strictly convex
complex Banach space `F` with `dim F ≥ 2`, `NA(X, F)` is not dense in `L(X, F)`. -/
theorem not_dense_NA_strictConvex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [StrictConvexSpace ℝ F] (hdim : 2 ≤ Module.rank ℂ F) :
    ¬ Dense (NA HardyQuotient F) := by
  obtain ⟨y₁, y₂, hind⟩ := exists_two_linIndep_of_two_le_rank hdim
  let T : HardyQuotient →L[ℂ] F := funcA.smulRight y₁ + funcB.smulRight y₂
  have hTu : T vecU = y₁ := by simp [T, funcA_vecU, funcB_vecU]
  have hTv : T vecV = y₂ := by simp [T, funcA_vecV, funcB_vecV]
  have hrank : 2 ≤ Module.rank ℂ (LinearMap.range T.toLinearMap) :=
    two_le_rank_of_two_linIndep (y₁ := ⟨y₁, ⟨vecU, hTu⟩⟩) (y₂ := ⟨y₂, ⟨vecV, hTv⟩⟩)
      fun a b hab => hind a b (congrArg Subtype.val hab)
  have hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := by
    have hle : LinearMap.range T.toLinearMap ≤ Submodule.span ℂ ({y₁, y₂} : Set F) := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert y₁ {y₂})))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem y₁ (Set.mem_singleton y₂))))
    have : FiniteDimensional ℂ (Submodule.span ℂ ({y₁, y₂} : Set F)) :=
      FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton y₂).insert y₁)
    exact Submodule.finiteDimensional_of_le hle
  intro hdense
  exact not_mem_closure_NA_of_finite_rank_ge_two T hfin hrank (hdense T)

/-- C2d (internal Corollary 2; paper Corollary 4, failure of Lindenstrauss property B). Every
strictly convex complex Banach space `F` with `dim F ≥ 2` fails Lindenstrauss's property B. -/
theorem not_hasPropertyB_strictConvex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [StrictConvexSpace ℝ F] (hdim : 2 ≤ Module.rank ℂ F) :
    ¬ HasPropertyB F := by
  intro hB
  let : NormedAddCommGroup HardyQuotient := hardyQuotientNormedAddCommGroup
  have : CompleteSpace HardyQuotient := hardyQuotientCompleteSpace
  have : Nontrivial HardyQuotient := hardyQuotientNontrivial
  exact not_dense_NA_strictConvex hdim (hB HardyQuotient)

/-! ### Strict convexity of `ℓ_p^n(ℂ)` (`1 < p < ∞`) and Corollaries 2e, 2e' -/

lemma strictConvexSpace_piLp (n : ℕ) (p : ENNReal) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p < ⊤) :
    StrictConvexSpace ℝ (PiLp p (fun _ : Fin n => ℂ)) := by
  let q : ℝ := p.toReal
  have hq1 : 1 < q := by
    have h1 : (1 : ℝ) = (1 : ENNReal).toReal := by simp
    rw [h1]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp2.ne).mpr hp1
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hnorm_pow : ∀ v : PiLp p (fun _ : Fin n => ℂ),
      ‖v‖ ^ q = ∑ i : Fin n, ‖v i‖ ^ q := by
    intro v
    rw [PiLp.norm_eq_sum hq0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  refine StrictConvexSpace.of_norm_combo_lt_one fun x y hx hy hne => ?_
  refine ⟨1 / 2, 1 / 2, add_halves 1, ?_⟩
  have hconv := strictConvexOn_rpow hq1
  have hterm_le : ∀ i : Fin n,
      ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i‖ ^ q ≤
        (1 / 2 : ℝ) * ‖x i‖ ^ q + (1 / 2 : ℝ) * ‖y i‖ ^ q := by
    intro i
    have htri : ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i‖ ≤
        (1 / 2 : ℝ) * ‖x i‖ + (1 / 2 : ℝ) * ‖y i‖ := by
      have h1 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i =
          (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • y i := rfl
      rw [h1]
      calc ‖(1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • y i‖
          ≤ ‖(1 / 2 : ℝ) • x i‖ + ‖(1 / 2 : ℝ) • y i‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖x i‖ + (1 / 2 : ℝ) * ‖y i‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    calc ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i‖ ^ q
        ≤ ((1 / 2 : ℝ) * ‖x i‖ + (1 / 2 : ℝ) * ‖y i‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) htri hq0.le
      _ ≤ (1 / 2 : ℝ) * ‖x i‖ ^ q + (1 / 2 : ℝ) * ‖y i‖ ^ q := by
          simpa [smul_eq_mul] using
            hconv.convexOn.2 (Set.mem_Ici.mpr (norm_nonneg (x i)))
              (Set.mem_Ici.mpr (norm_nonneg (y i)))
              (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (add_halves 1)
  have hex : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
    by_contra h
    push Not at h
    exact hne (PiLp.ext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm_lt : ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i₀‖ ^ q <
      (1 / 2 : ℝ) * ‖x i₀‖ ^ q + (1 / 2 : ℝ) * ‖y i₀‖ ^ q := by
    by_cases hnorm_eq : ‖x i₀‖ = ‖y i₀‖
    · have hr_pos : 0 < ‖x i₀‖ := by
        by_contra h0
        push Not at h0
        have hx0 : x i₀ = 0 := norm_le_zero_iff.mp h0
        have hy0 : y i₀ = 0 := norm_le_zero_iff.mp (by linarith)
        exact hi₀ (hx0.trans hy0.symm)
      have hmid_lt : ‖(1 / 2 : ℝ) • x i₀ + (1 / 2 : ℝ) • y i₀‖ < ‖x i₀‖ := by
        have hpara : ‖x i₀ + y i₀‖ ^ 2 + ‖x i₀ - y i₀‖ ^ 2 = 2 * ‖x i₀‖ ^ 2 + 2 * ‖y i₀‖ ^ 2 := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
          ring
        have hdiff_pos : 0 < ‖x i₀ - y i₀‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi₀))
        have hsq_lt : ‖(1 / 2 : ℝ) • x i₀ + (1 / 2 : ℝ) • y i₀‖ ^ 2 < ‖x i₀‖ ^ 2 := by
          have h1 : (1 / 2 : ℝ) • x i₀ + (1 / 2 : ℝ) • y i₀ = (1 / 2 : ℝ) • (x i₀ + y i₀) := by
            rw [smul_add]
          rw [h1, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow]
          rw [hnorm_eq] at hpara
          nlinarith
        nlinarith [norm_nonneg ((1 / 2 : ℝ) • x i₀ + (1 / 2 : ℝ) • y i₀)]
      have hlt_pow : ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i₀‖ ^ q < ‖x i₀‖ ^ q :=
        Real.rpow_lt_rpow (norm_nonneg _) hmid_lt hq0
      have hrhs : (1 / 2 : ℝ) * ‖x i₀‖ ^ q + (1 / 2 : ℝ) * ‖y i₀‖ ^ q = ‖x i₀‖ ^ q := by
        rw [hnorm_eq]; ring
      rwa [hrhs]
    · have htri : ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i₀‖ ≤
          (1 / 2 : ℝ) * ‖x i₀‖ + (1 / 2 : ℝ) * ‖y i₀‖ := by
        have h1 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i₀ =
            (1 / 2 : ℝ) • x i₀ + (1 / 2 : ℝ) • y i₀ := rfl
        rw [h1]
        calc ‖(1 / 2 : ℝ) • x i₀ + (1 / 2 : ℝ) • y i₀‖
            ≤ ‖(1 / 2 : ℝ) • x i₀‖ + ‖(1 / 2 : ℝ) • y i₀‖ := norm_add_le _ _
          _ = (1 / 2 : ℝ) * ‖x i₀‖ + (1 / 2 : ℝ) * ‖y i₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      calc ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i₀‖ ^ q
          ≤ ((1 / 2 : ℝ) * ‖x i₀‖ + (1 / 2 : ℝ) * ‖y i₀‖) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) htri hq0.le
        _ < (1 / 2 : ℝ) * ‖x i₀‖ ^ q + (1 / 2 : ℝ) * ‖y i₀‖ ^ q := by
            simpa [smul_eq_mul] using
              hconv.2 (Set.mem_Ici.mpr (norm_nonneg (x i₀)))
                (Set.mem_Ici.mpr (norm_nonneg (y i₀))) hnorm_eq
                (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (add_halves 1)
  have hsum_lt : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ q < 1 := by
    rw [hnorm_pow]
    calc ∑ i : Fin n, ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i‖ ^ q
        < ∑ i : Fin n, ((1 / 2 : ℝ) * ‖x i‖ ^ q + (1 / 2 : ℝ) * ‖y i‖ ^ q) :=
          Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
      _ = (1 / 2 : ℝ) * (∑ i : Fin n, ‖x i‖ ^ q) + (1 / 2 : ℝ) * (∑ i : Fin n, ‖y i‖ ^ q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * ‖x‖ ^ q + (1 / 2 : ℝ) * ‖y‖ ^ q := by rw [← hnorm_pow x, ← hnorm_pow y]
      _ = 1 := by rw [hx, hy, Real.one_rpow]; ring
  by_contra hge
  push Not at hge
  have hpow_ge : (1 : ℝ) ≤ ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ q := by
    simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hge hq0.le
  linarith

/-- C2e (internal Corollary 2; paper Corollary 9, finite-dimensional `ℓ_p^n(ℂ)` examples). For
every `1 < p < ∞` and `n ≥ 2`, `ℓ_p^n(ℂ)` is strictly convex of dimension `≥ 2`, `NA(X, ℓ_p^n(ℂ))`
is not dense, and `ℓ_p^n(ℂ)` fails Lindenstrauss's property B. -/
theorem not_hasPropertyB_piLp (n : ℕ) (hn : 2 ≤ n) (p : ENNReal) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p < ⊤) :
    StrictConvexSpace ℝ (PiLp p (fun _ : Fin n => ℂ)) ∧
      2 ≤ Module.rank ℂ (PiLp p (fun _ : Fin n => ℂ)) ∧
      ¬ Dense (NA HardyQuotient (PiLp p (fun _ : Fin n => ℂ))) ∧
      ¬ HasPropertyB (PiLp p (fun _ : Fin n => ℂ)) := by
  have hsc : StrictConvexSpace ℝ (PiLp p (fun _ : Fin n => ℂ)) :=
    strictConvexSpace_piLp n p hp1 hp2
  have hdim : 2 ≤ Module.rank ℂ (PiLp p (fun _ : Fin n => ℂ)) := by
    have hr : Module.rank ℂ (PiLp p (fun _ : Fin n => ℂ)) = (n : Cardinal) := by
      rw [(WithLp.linearEquiv p ℂ (Fin n → ℂ)).rank_eq, rank_fin_fun]
    rw [hr]
    exact_mod_cast hn
  exact ⟨hsc, hdim, not_dense_NA_strictConvex hdim, not_hasPropertyB_strictConvex hdim⟩

/-- C2e' (internal Corollary 2; paper Corollary 10, `ℓ₂²(ℂ)` specialization). Complex `ℓ₂²(ℂ)` is
strictly convex, `NA(X, ℓ₂²(ℂ))` is not dense in `L(X, ℓ₂²(ℂ))`, and `ℓ₂²(ℂ)` fails Lindenstrauss's
property B. -/
theorem not_hasPropertyB_euclideanTwo :
    StrictConvexSpace ℝ (EuclideanSpace ℂ (Fin 2)) ∧
      ¬ Dense (NA HardyQuotient (EuclideanSpace ℂ (Fin 2))) ∧
      ¬ HasPropertyB (EuclideanSpace ℂ (Fin 2)) := by
  have h := not_hasPropertyB_piLp 2 le_rfl 2 (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end ComplexHardyQuotient
