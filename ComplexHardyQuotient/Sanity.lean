/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ComplexHardyQuotient
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

set_option autoImplicit false

/-!
# Specification Sanity Checks and Hypothesis-Satisfiability Witnesses

Contains eight affirmative/negative calibration test pairs (16 tests total) exercising key
specification definitions, separate from the recorded local specification comparison covering all
13 core definitions, and provides explicit hypothesis-satisfiability witnesses for every quantified
compared theorem.
-/

@[expose] public section

namespace ComplexHardyQuotient.Sanity

open MeasureTheory AddCircle ComplexHardyQuotient

/-! ### Local helpers (built directly over the specification definitions) -/

private lemma fourierCoeff_fourierLp_eq (p : ENNReal) [Fact (1 ≤ p)] (m n : ℤ) :
    fourierCoeff (T := (1 : ℝ)) ((fourierLp (T := (1 : ℝ)) p m : Lp ℂ p circleMeasure) : CircleT → ℂ) n =
      if m = n then 1 else 0 := by
  rw [congrFun (fourierCoeff_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) p m)) n,
    congrFun (fourierCoeff_fourier (T := (1 : ℝ)) m) n, Pi.single_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma norm_fourierLp_one (n : ℤ) :
    ‖(fourierLp (T := (1 : ℝ)) 1 n : L1Circle)‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  have hae : (fun t : CircleT => ‖(fourierLp (T := (1 : ℝ)) 1 n : CircleT → ℂ) t‖) =ᵐ[circleMeasure]
      fun _ => (1 : ℝ) := by
    filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 1 n] with t ht
    rw [ht]; simp
  rw [integral_congr_ae hae]; simp

private noncomputable def sanityCoeffCLM (n : ℤ) : L1Circle →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) n
      map_add' := fun f g => by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f g)) n]
        simp only [fourierCoeff, Pi.add_apply, smul_eq_mul, mul_add]
        exact integral_add
          (((Lp.memLp f).integrable le_rfl).bdd_mul (c := 1)
            (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun _ => by simp))
          (((Lp.memLp g).integrable le_rfl).bdd_mul (c := 1)
            (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun _ => by simp))
      map_smul' := fun c f => by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c f)) n]
        simp only [fourierCoeff, Pi.smul_apply, RingHom.id_apply]
        have h : (fun t => fourier (T := (1 : ℝ)) (-n) t • (c • (f : CircleT → ℂ) t)) =
            fun t => c • (fourier (T := (1 : ℝ)) (-n) t • (f : CircleT → ℂ) t) := by
          ext t; exact smul_comm _ _ _
        rw [h, integral_smul] }
    1
    (fun g => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, fourierCoeff]
      rw [one_mul]
      calc ‖∫ t : CircleT, fourier (T := (1 : ℝ)) (-n) t • (g : CircleT → ℂ) t ∂circleMeasure‖
          ≤ ∫ t : CircleT, ‖fourier (T := (1 : ℝ)) (-n) t • (g : CircleT → ℂ) t‖ ∂circleMeasure :=
            norm_integral_le_integral_norm _
        _ = ∫ t : CircleT, ‖(g : CircleT → ℂ) t‖ ∂circleMeasure := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            dsimp only; rw [norm_smul]; simp
        _ = ‖g‖ := (L1.norm_eq_integral_norm g).symm)

private noncomputable def sanityLiftQ (φ : L1Circle →L[ℂ] ℂ)
    (hvan : ∀ h ∈ H1Zero, φ h = 0) : HardyQuotient →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (H1Zero.liftQ φ.toLinearMap fun h hh => by simpa using hvan h hh)
    ‖φ‖
    (fun x => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      by_cases h0 : ‖φ‖ = 0
      · obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective H1Zero x
        have hfg : φ g = 0 := norm_le_zero_iff.mp (by simpa [h0] using φ.le_opNorm g)
        change ‖φ g‖ ≤ ‖φ‖ * _ + ε
        simp [hfg, h0, hε.le]
      · have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm h0)
        obtain ⟨g, rfl, hg⟩ := Submodule.Quotient.norm_mk_lt x (div_pos hε hpos)
        calc ‖(H1Zero.liftQ φ.toLinearMap _) (Submodule.Quotient.mk g)‖
            = ‖φ g‖ := rfl
          _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
          _ ≤ ‖φ‖ * (‖(Submodule.Quotient.mk g : HardyQuotient)‖ + ε / ‖φ‖) :=
              mul_le_mul_of_nonneg_left hg.le hpos.le
          _ = ‖φ‖ * ‖(Submodule.Quotient.mk g : HardyQuotient)‖ + ε := by
              rw [mul_add, mul_div_cancel₀ _ h0])

private noncomputable def sanityA : HardyQuotient →L[ℂ] ℂ :=
  sanityLiftQ (sanityCoeffCLM 0) fun _ hh => hh 0 le_rfl

private noncomputable def sanityB : HardyQuotient →L[ℂ] ℂ :=
  sanityLiftQ (sanityCoeffCLM (-1)) fun _ hh => hh (-1) (by omega)

private noncomputable def sanityU : HardyQuotient :=
  quotientMap (fourierLp (T := (1 : ℝ)) 1 0)

private noncomputable def sanityV : HardyQuotient :=
  quotientMap (fourierLp (T := (1 : ℝ)) 1 (-1))

private lemma sanityCoeffCLM_norm_le (n : ℤ) : ‖sanityCoeffCLM n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma sanityLiftQ_norm_le (φ : L1Circle →L[ℂ] ℂ) (hvan : ∀ h ∈ H1Zero, φ h = 0) :
    ‖sanityLiftQ φ hvan‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (ContinuousLinearMap.opNorm_nonneg φ) _

private lemma sanityA_norm_le : ‖sanityA‖ ≤ 1 :=
  (sanityLiftQ_norm_le _ _).trans (sanityCoeffCLM_norm_le 0)

private lemma sanityB_norm_le : ‖sanityB‖ ≤ 1 :=
  (sanityLiftQ_norm_le _ _).trans (sanityCoeffCLM_norm_le (-1))

private lemma sanityA_U : sanityA sanityU = 1 := by
  change fourierCoeff (T := (1 : ℝ)) (fourierLp (T := (1 : ℝ)) 1 0 : CircleT → ℂ) 0 = 1
  rw [fourierCoeff_fourierLp_eq]; simp

private lemma sanityB_U : sanityB sanityU = 0 := by
  change fourierCoeff (T := (1 : ℝ)) (fourierLp (T := (1 : ℝ)) 1 0 : CircleT → ℂ) (-1) = 0
  rw [fourierCoeff_fourierLp_eq]; simp

private lemma sanityA_V : sanityA sanityV = 0 := by
  change fourierCoeff (T := (1 : ℝ)) (fourierLp (T := (1 : ℝ)) 1 (-1) : CircleT → ℂ) 0 = 0
  rw [fourierCoeff_fourierLp_eq]; simp

private lemma sanityB_V : sanityB sanityV = 1 := by
  change fourierCoeff (T := (1 : ℝ)) (fourierLp (T := (1 : ℝ)) 1 (-1) : CircleT → ℂ) (-1) = 1
  rw [fourierCoeff_fourierLp_eq]; simp

private lemma norm_sanityU : ‖sanityU‖ = 1 := by
  apply le_antisymm
  · exact (Submodule.Quotient.norm_mk_le H1Zero _).trans_eq (norm_fourierLp_one 0)
  · calc (1 : ℝ) = ‖sanityA sanityU‖ := by rw [sanityA_U, norm_one]
      _ ≤ ‖sanityA‖ * ‖sanityU‖ := sanityA.le_opNorm sanityU
      _ ≤ 1 * ‖sanityU‖ := mul_le_mul_of_nonneg_right sanityA_norm_le (norm_nonneg _)
      _ = ‖sanityU‖ := one_mul _

private lemma norm_sanityA : ‖sanityA‖ = 1 := by
  apply le_antisymm sanityA_norm_le
  calc (1 : ℝ) = ‖sanityA sanityU‖ := by rw [sanityA_U, norm_one]
    _ ≤ ‖sanityA‖ * ‖sanityU‖ := sanityA.le_opNorm sanityU
    _ = ‖sanityA‖ := by rw [norm_sanityU, mul_one]

private noncomputable def sanityT0 : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 ![sanityA x, sanityB x]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
    (Real.sqrt 2)
    (fun x => by
      have hsq : ‖WithLp.toLp 2 ![sanityA x, sanityB x]‖ ^ 2 = ‖sanityA x‖ ^ 2 + ‖sanityB x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      have ha : ‖sanityA x‖ ≤ ‖x‖ := (sanityA.le_opNorm x).trans
        (by rw [norm_sanityA, one_mul])
      have hb : ‖sanityB x‖ ≤ ‖x‖ := (sanityB.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right sanityB_norm_le (norm_nonneg x)).trans_eq (one_mul _))
      have hle : ‖WithLp.toLp 2 ![sanityA x, sanityB x]‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
        rw [hsq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [norm_nonneg (sanityA x), norm_nonneg (sanityB x), norm_nonneg x]
      exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)))

private lemma sanityT0_isExplicit : IsExplicitOpT0 sanityT0 := by
  intro g
  ext i
  fin_cases i
  · change fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) 0 = _
    simp [fourierCoeff]
  · change fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) (-1) = _
    simp [fourierCoeff, smul_eq_mul]

private lemma strictConvexSpace_complex : StrictConvexSpace ℝ ℂ := by
  refine StrictConvexSpace.of_norm_combo_lt_one fun x y hx hy hne => ?_
  refine ⟨1 / 2, 1 / 2, add_halves 1, ?_⟩
  have hpara : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq_lt : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 < 1 := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow]
    rw [hx, hy] at hpara
    nlinarith
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)]

private lemma strictConvexSpace_euclideanTwo : StrictConvexSpace ℝ (EuclideanSpace ℂ (Fin 2)) := by
  refine StrictConvexSpace.of_norm_combo_lt_one fun x y hx hy hne => ?_
  refine ⟨1 / 2, 1 / 2, add_halves 1, ?_⟩
  have hpara : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq_lt : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 < 1 := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow]
    rw [hx, hy] at hpara
    nlinarith
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)]

/-! ### Affirmative and negative definition checks -/

theorem sanity_fourierSubmodule_pos :
    fourierLp (T := (1 : ℝ)) 1 1 ∈ fourierSubmodule 1 le_rfl (· ≤ 0) := by
  intro n hn
  rw [fourierCoeff_fourierLp_eq]
  have hne : (1 : ℤ) ≠ n := by omega
  simp [hne]

theorem sanity_fourierSubmodule_neg :
    fourierLp (T := (1 : ℝ)) 1 0 ∉ fourierSubmodule 1 le_rfl (· ≤ 0) := by
  intro hmem
  have h0 := hmem 0 le_rfl
  rw [fourierCoeff_fourierLp_eq] at h0
  simp at h0

theorem sanity_H1Zero_pos : fourierLp (T := (1 : ℝ)) 1 1 ∈ H1Zero :=
  sanity_fourierSubmodule_pos

theorem sanity_H1Zero_neg : fourierLp (T := (1 : ℝ)) 1 0 ∉ H1Zero :=
  sanity_fourierSubmodule_neg

theorem sanity_HInfty_pos : fourierLp (T := (1 : ℝ)) ⊤ 0 ∈ HInfty := by
  intro n hn
  rw [fourierCoeff_fourierLp_eq]
  have hne : (0 : ℤ) ≠ n := by omega
  simp [hne]

theorem sanity_HInfty_neg : fourierLp (T := (1 : ℝ)) ⊤ (-1) ∉ HInfty := by
  intro hmem
  have h0 := hmem (-1) (by omega)
  rw [fourierCoeff_fourierLp_eq] at h0
  simp at h0

theorem sanity_quotientMap_pos : quotientMap 0 = 0 := map_zero quotientMap

theorem sanity_quotientMap_neg : quotientMap (fourierLp (T := (1 : ℝ)) 1 0) ≠ 0 := by
  intro h0
  have h1 := sanityA_U
  change sanityA (quotientMap (fourierLp (T := (1 : ℝ)) 1 0)) = 1 at h1
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

theorem sanity_attainsNorm_pos : AttainsNorm (ContinuousLinearMap.id ℂ ℂ) :=
  ⟨1, norm_one, by simp⟩

theorem sanity_attainsNorm_neg :
    ¬ AttainsNorm (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] ℂ) := by
  rintro ⟨x, hx, _⟩
  have h0 : x = 0 := Subsingleton.elim x 0
  rw [h0, norm_zero] at hx
  exact zero_ne_one hx

theorem sanity_NA_pos : ContinuousLinearMap.id ℂ ℂ ∈ NA ℂ ℂ :=
  sanity_attainsNorm_pos

theorem sanity_NA_neg :
    (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] ℂ) ∉ NA (EuclideanSpace ℂ (Fin 0)) ℂ :=
  sanity_attainsNorm_neg

theorem sanity_hasPropertyB_pos : HasPropertyB (EuclideanSpace ℂ (Fin 0)) := by
  intro Y _ _ _ hnt
  have huniv : NA Y (EuclideanSpace ℂ (Fin 0)) = Set.univ := by
    ext T
    simp only [Set.mem_univ, iff_true]
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let x : Y := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hx : ‖x‖ = 1 := by
      simp only [x, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le)]
      exact inv_mul_cancel₀ hyn.ne'
    have hT0 : T = 0 := Subsingleton.elim T 0
    refine ⟨x, hx, ?_⟩
    simp [hT0]
  rw [huniv]
  exact dense_univ

/-! #### Negative calibration test for `HasPropertyB` (Lindenstrauss 1963, Prop. 4) -/

/-- Weighted atomic measure `μ = ∑_{n=0}^∞ 2^{-n} δ_n` on `ℕ` (total mass `2`). -/
noncomputable def sanityNatMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n) • Measure.dirac n

private lemma sanityNatMeasure_univ : sanityNatMeasure Set.univ = ENNReal.ofReal 2 := by
  rw [sanityNatMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hasSum_geometric_two.summable,
    hasSum_geometric_two.tsum_eq]

instance sanityNatMeasure_isFiniteMeasure : IsFiniteMeasure sanityNatMeasure :=
  ⟨by rw [sanityNatMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma sanityNatMeasure_singleton_ne_zero (n : ℕ) :
    sanityNatMeasure ({n} : Set ℕ) ≠ 0 := by
  have hle : (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) • Measure.dirac n) ({n} : Set ℕ) ≤
      sanityNatMeasure ({n} : Set ℕ) :=
    Measure.le_sum (fun k : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ k) • Measure.dirac k) n ({n} : Set ℕ)
  have hpos : 0 < (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) • Measure.dirac n) ({n} : Set ℕ) := by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton n),
      Set.indicator_of_mem (Set.mem_singleton n), Pi.one_apply, mul_one]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact ne_of_gt (lt_of_lt_of_le hpos hle)

private lemma sanityC0_memLp (f : ZeroAtInftyContinuousMap ℕ ℂ) :
    MemLp (f : ℕ → ℂ) 2 sanityNatMeasure :=
  MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun n => f.toBCF.norm_coe_le_norm n)

/-- Canonical `ℂ`-linear injection `c₀(ℕ, ℂ) → L²(ℕ, μ)`. -/
noncomputable def sanityNatL2Map :
    ZeroAtInftyContinuousMap ℕ ℂ →ₗ[ℂ] Lp ℂ 2 sanityNatMeasure where
  toFun f :=
    (MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun n => f.toBCF.norm_coe_le_norm n)).toLp (f : ℕ → ℂ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(sanityC0_memLp (f + g)).coeFn_toLp, Lp.coeFn_add (sanityC0_memLp f |>.toLp _)
      (sanityC0_memLp g |>.toLp _), (sanityC0_memLp f).coeFn_toLp,
      (sanityC0_memLp g).coeFn_toLp] with n h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(sanityC0_memLp (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((sanityC0_memLp f).toLp _), (sanityC0_memLp f).coeFn_toLp] with n h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    rfl

private lemma sanityNatL2Map_injective : Function.Injective sanityNatL2Map := by
  intro f g hfg
  have hae : (f : ℕ → ℂ) =ᵐ[sanityNatMeasure] (g : ℕ → ℂ) := by
    filter_upwards [(sanityC0_memLp f).coeFn_toLp, (sanityC0_memLp g).coeFn_toLp,
      Lp.ext_iff.mp hfg] with n hf hg hEq
    change ((sanityC0_memLp f).toLp (f : ℕ → ℂ) : ℕ → ℂ) n =
      ((sanityC0_memLp g).toLp (g : ℕ → ℂ) : ℕ → ℂ) n at hEq
    rw [← hf, ← hg, hEq]
  ext n
  by_contra hne
  have hsub : ({n} : Set ℕ) ⊆ {k | ¬ f k = g k} := by
    intro k hk
    rw [Set.mem_singleton_iff] at hk
    subst hk
    exact hne
  have hzero : sanityNatMeasure ({n} : Set ℕ) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  exact sanityNatMeasure_singleton_ne_zero n hzero

private lemma norm_sanityNatL2Map_le (f : ZeroAtInftyContinuousMap ℕ ℂ) :
    ‖sanityNatL2Map f‖ ≤ Real.sqrt 2 * ‖f‖ := by
  rw [Lp.norm_def]
  have he : eLpNorm ((sanityNatL2Map f : Lp ℂ 2 sanityNatMeasure) : ℕ → ℂ) 2 sanityNatMeasure ≤
      sanityNatMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal ‖f‖ := by
    change eLpNorm (((sanityC0_memLp f).toLp (f : ℕ → ℂ) : Lp ℂ 2 sanityNatMeasure) : ℕ → ℂ) 2
      sanityNatMeasure ≤ _
    rw [eLpNorm_congr_ae (sanityC0_memLp f).coeFn_toLp]
    exact eLpNorm_le_of_ae_bound (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun n => f.toBCF.norm_coe_le_norm n)
  have hfin : sanityNatMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal ‖f‖ ≠ ⊤ := by
    rw [sanityNatMeasure_univ]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  calc (eLpNorm ((sanityNatL2Map f : Lp ℂ 2 sanityNatMeasure) : ℕ → ℂ) 2 sanityNatMeasure).toReal
      ≤ (sanityNatMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal ‖f‖).toReal :=
        ENNReal.toReal_mono hfin he
    _ = (sanityNatMeasure Set.univ).toReal ^ (1 / (2 : ℝ)) * ‖f‖ := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg f)]
        simp [one_div]
    _ = Real.sqrt 2 * ‖f‖ := by
        rw [sanityNatMeasure_univ, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]

/-- Graph map `c₀(ℕ, ℂ) → c₀(ℕ, ℂ) ×₂ L²(ℕ, μ)`. -/
noncomputable def sanityGraphMap :
    ZeroAtInftyContinuousMap ℕ ℂ →ₗ[ℂ]
      WithLp 2 (ZeroAtInftyContinuousMap ℕ ℂ × Lp ℂ 2 sanityNatMeasure) where
  toFun f := WithLp.toLp 2 (f, sanityNatL2Map f)
  map_add' f g := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [map_add]
  map_smul' c f := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> simp [map_smul]

/-- Strictly convex complex normed space (`c₀(ℕ, ℂ)` with norm `√(‖f‖_∞² + ‖f‖_{L²(μ)}²)`)
used as a negative calibration target for `HasPropertyB` (Lindenstrauss 1963, Prop. 4). -/
structure sanityStrictlyConvexC0 where
  val : ZeroAtInftyContinuousMap ℕ ℂ

private lemma sanityStrictlyConvexC0_ext {x y : sanityStrictlyConvexC0}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance : AddCommGroup sanityStrictlyConvexC0 where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg sanityStrictlyConvexC0.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := by cases x; exact congrArg sanityStrictlyConvexC0.mk (zero_add _)
  add_zero x := by cases x; exact congrArg sanityStrictlyConvexC0.mk (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg sanityStrictlyConvexC0.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg sanityStrictlyConvexC0.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg sanityStrictlyConvexC0.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg sanityStrictlyConvexC0.mk (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg sanityStrictlyConvexC0.mk (by
    change (Int.negSucc n) • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel x := congrArg sanityStrictlyConvexC0.mk (neg_add_cancel x.val)
  add_comm x y := congrArg sanityStrictlyConvexC0.mk (add_comm x.val y.val)

noncomputable instance : Module ℂ sanityStrictlyConvexC0 where
  smul c x := ⟨c • x.val⟩
  one_smul x := by cases x; exact congrArg sanityStrictlyConvexC0.mk (one_smul ℂ _)
  mul_smul a b x := congrArg sanityStrictlyConvexC0.mk (mul_smul a b x.val)
  smul_zero c := congrArg sanityStrictlyConvexC0.mk (smul_zero c)
  smul_add c x y := congrArg sanityStrictlyConvexC0.mk (smul_add c x.val y.val)
  add_smul a b x := congrArg sanityStrictlyConvexC0.mk (add_smul a b x.val)
  zero_smul x := congrArg sanityStrictlyConvexC0.mk (zero_smul ℂ x.val)

noncomputable def sanityToProdAddHom :
    sanityStrictlyConvexC0 →+
      WithLp 2 (ZeroAtInftyContinuousMap ℕ ℂ × Lp ℂ 2 sanityNatMeasure) where
  toFun x := sanityGraphMap x.val
  map_zero' := sanityGraphMap.map_zero
  map_add' x y := sanityGraphMap.map_add x.val y.val

noncomputable instance : NormedAddCommGroup sanityStrictlyConvexC0 :=
  NormedAddCommGroup.induced sanityStrictlyConvexC0 _ sanityToProdAddHom
    (fun x y h => by
      cases x; cases y
      exact congrArg sanityStrictlyConvexC0.mk (congrArg (fun u => (WithLp.ofLp u).1) h))

noncomputable instance : NormedSpace ℂ sanityStrictlyConvexC0 where
  norm_smul_le c x := by
    change ‖sanityGraphMap (c • x.val)‖ ≤ ‖c‖ * ‖sanityGraphMap x.val‖
    rw [map_smul]
    exact norm_smul_le c (sanityGraphMap x.val)

private lemma sanityStrictlyConvexC0_norm_sq (x : sanityStrictlyConvexC0) :
    ‖x‖ ^ 2 = ‖x.val‖ ^ 2 + ‖sanityNatL2Map x.val‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (sanityGraphMap x.val)

private lemma strictConvexSpace_sanityStrictlyConvexC0 :
    StrictConvexSpace ℝ sanityStrictlyConvexC0 := by
  refine StrictConvexSpace.of_norm_combo_lt_one fun x y hx hy hne => ?_
  refine ⟨1 / 2, 1 / 2, add_halves 1, ?_⟩
  have hfst_ne : x.val ≠ y.val := fun h => hne (sanityStrictlyConvexC0_ext h)
  have hsnd_ne : sanityNatL2Map x.val ≠ sanityNatL2Map y.val :=
    fun h => hfst_ne (sanityNatL2Map_injective h)
  have hx_sq : ‖x.val‖ ^ 2 + ‖sanityNatL2Map x.val‖ ^ 2 = 1 := by
    have h1 := sanityStrictlyConvexC0_norm_sq x
    rw [hx, one_pow] at h1
    exact h1.symm
  have hy_sq : ‖y.val‖ ^ 2 + ‖sanityNatL2Map y.val‖ ^ 2 = 1 := by
    have h1 := sanityStrictlyConvexC0_norm_sq y
    rw [hy, one_pow] at h1
    exact h1.symm
  have hmid_val : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y).val =
      (1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • y.val := rfl
  have hmid_sq : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 =
      ‖(1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • y.val‖ ^ 2 +
        ‖(1 / 2 : ℝ) • sanityNatL2Map x.val + (1 / 2 : ℝ) • sanityNatL2Map y.val‖ ^ 2 := by
    rw [sanityStrictlyConvexC0_norm_sq, hmid_val, map_add,
      sanityNatL2Map.map_smul_of_tower, sanityNatL2Map.map_smul_of_tower]
  have hfst_le : ‖(1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • y.val‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x.val‖ ^ 2 + (1 / 2 : ℝ) * ‖y.val‖ ^ 2 := by
    have htri : ‖(1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • y.val‖ ≤
        (1 / 2 : ℝ) * ‖x.val‖ + (1 / 2 : ℝ) * ‖y.val‖ := by
      calc ‖(1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • y.val‖
          ≤ ‖(1 / 2 : ℝ) • x.val‖ + ‖(1 / 2 : ℝ) • y.val‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖x.val‖ + (1 / 2 : ℝ) * ‖y.val‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [norm_nonneg ((1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • y.val), sq_nonneg (‖x.val‖ - ‖y.val‖)]
  have hsnd_lt : ‖(1 / 2 : ℝ) • sanityNatL2Map x.val + (1 / 2 : ℝ) • sanityNatL2Map y.val‖ ^ 2 <
      (1 / 2 : ℝ) * ‖sanityNatL2Map x.val‖ ^ 2 + (1 / 2 : ℝ) * ‖sanityNatL2Map y.val‖ ^ 2 := by
    have hpara := parallelogram_law_with_norm ℝ (sanityNatL2Map x.val) (sanityNatL2Map y.val)
    have hdiff_pos : 0 < ‖sanityNatL2Map x.val - sanityNatL2Map y.val‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hsnd_ne))
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow]
    nlinarith
  have hsq_lt : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 < 1 := by linarith
  by_contra hge
  push Not at hge
  have h1 : (1 : ℝ) ^ 2 ≤ ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 :=
    pow_le_pow_left₀ zero_le_one hge 2
  linarith

private def sanityC0Basis (n : ℕ) : ZeroAtInftyContinuousMap ℕ ℂ where
  toFun k := if k = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with k hk
    simp [ne_of_gt hk]

private lemma norm_sanityC0Basis (n : ℕ) : ‖sanityC0Basis n‖ = 1 := by
  apply le_antisymm
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro k
    change ‖(if k = n then (1 : ℂ) else 0)‖ ≤ 1
    split_ifs <;> simp
  · have h := (sanityC0Basis n).toBCF.norm_coe_le_norm n
    simpa [sanityC0Basis] using h

theorem sanity_hasPropertyB_neg : ¬ HasPropertyB sanityStrictlyConvexC0 := by
  intro hB
  have hnt : Nontrivial (ZeroAtInftyContinuousMap ℕ ℂ) :=
    ⟨⟨sanityC0Basis 0, 0, fun h => by
      have h1 := norm_sanityC0Basis 0
      rw [h, norm_zero] at h1
      exact zero_ne_one h1⟩⟩
  have hdense : Dense (NA (ZeroAtInftyContinuousMap ℕ ℂ) sanityStrictlyConvexC0) :=
    hB (ZeroAtInftyContinuousMap ℕ ℂ)
  let J : ZeroAtInftyContinuousMap ℕ ℂ →L[ℂ] sanityStrictlyConvexC0 :=
    LinearMap.mkContinuous
      ({ toFun := fun f => (⟨f⟩ : sanityStrictlyConvexC0)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        ZeroAtInftyContinuousMap ℕ ℂ →ₗ[ℂ] sanityStrictlyConvexC0)
      (1 + Real.sqrt 2)
      (fun f => by
        have hsq : ‖(⟨f⟩ : sanityStrictlyConvexC0)‖ ^ 2 = ‖f‖ ^ 2 + ‖sanityNatL2Map f‖ ^ 2 :=
          sanityStrictlyConvexC0_norm_sq ⟨f⟩
        have hl2 : ‖sanityNatL2Map f‖ ≤ Real.sqrt 2 * ‖f‖ := norm_sanityNatL2Map_le f
        have hle : ‖(⟨f⟩ : sanityStrictlyConvexC0)‖ ^ 2 ≤ ((1 + Real.sqrt 2) * ‖f‖) ^ 2 := by
          have hsq2 : ‖sanityNatL2Map f‖ ^ 2 ≤ (Real.sqrt 2 * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hl2 2
          nlinarith [norm_nonneg f, Real.sqrt_nonneg 2]
        exact le_of_sq_le_sq hle (mul_nonneg (by positivity) (norm_nonneg f)))
  have hJ_basis : ∀ n : ℕ, (1 : ℝ) ≤ ‖J (sanityC0Basis n)‖ := by
    intro n
    have hsq : ‖J (sanityC0Basis n)‖ ^ 2 =
        ‖sanityC0Basis n‖ ^ 2 + ‖sanityNatL2Map (sanityC0Basis n)‖ ^ 2 :=
      sanityStrictlyConvexC0_norm_sq ⟨sanityC0Basis n⟩
    rw [norm_sanityC0Basis n, one_pow] at hsq
    nlinarith [norm_nonneg (J (sanityC0Basis n)), sq_nonneg ‖sanityNatL2Map (sanityC0Basis n)‖]
  obtain ⟨S, hS_mem, hS_dist⟩ := Metric.mem_closure_iff.mp (hdense J) 1 zero_lt_one
  rw [dist_comm, dist_eq_norm] at hS_dist
  have hS_vanish : ∃ n : ℕ, S (sanityC0Basis n) = 0 := by
    by_cases hS0 : S = 0
    · exact ⟨0, by simp [hS0]⟩
    · have hS_pos : 0 < ‖S‖ := by
        by_contra h0
        push Not at h0
        have hSeq : ‖S‖ = 0 := le_antisymm h0 (ContinuousLinearMap.opNorm_nonneg S)
        exact hS0 (ContinuousLinearMap.ext fun z => norm_le_zero_iff.mp (by
          simpa [hSeq] using S.le_opNorm z))
      obtain ⟨x, hx_norm, hSx_norm⟩ := hS_mem
      have h0 : Filter.Tendsto (x : ℕ → ℂ) Filter.atTop (nhds 0) := by
        simpa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
          zero_at_infty x
      have hev : ∀ᶠ n in Filter.atTop, ‖x n‖ < 1 / 2 := by
        have := Metric.tendsto_nhds.mp h0 (1 / 2) (by norm_num)
        simpa [dist_zero_right] using this
      obtain ⟨n, hn⟩ := hev.exists
      have hplus : ‖x + (1 / 2 : ℝ) • sanityC0Basis n‖ ≤ 1 := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
          BoundedContinuousFunction.norm_le zero_le_one]
        intro k
        change ‖x k + (1 / 2 : ℝ) • (if k = n then (1 : ℂ) else 0)‖ ≤ 1
        by_cases hkn : k = n
        · subst hkn
          simp only [↓reduceIte]
          calc ‖x k + (1 / 2 : ℝ) • (1 : ℂ)‖
              ≤ ‖x k‖ + ‖(1 / 2 : ℝ) • (1 : ℂ)‖ := norm_add_le _ _
            _ ≤ 1 / 2 + 1 / 2 := by
                rw [norm_smul, norm_one, mul_one,
                  Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
                linarith
            _ = 1 := by norm_num
        · simp only [hkn, ↓reduceIte, smul_zero, add_zero]
          exact (x.toBCF.norm_coe_le_norm k).trans_eq hx_norm
      have hminus : ‖x - (1 / 2 : ℝ) • sanityC0Basis n‖ ≤ 1 := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
          BoundedContinuousFunction.norm_le zero_le_one]
        intro k
        change ‖x k - (1 / 2 : ℝ) • (if k = n then (1 : ℂ) else 0)‖ ≤ 1
        by_cases hkn : k = n
        · subst hkn
          simp only [↓reduceIte]
          calc ‖x k - (1 / 2 : ℝ) • (1 : ℂ)‖
              ≤ ‖x k‖ + ‖(1 / 2 : ℝ) • (1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 / 2 + 1 / 2 := by
                rw [norm_smul, norm_one, mul_one,
                  Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
                linarith
            _ = 1 := by norm_num
        · simp only [hkn, ↓reduceIte, smul_zero, sub_zero]
          exact (x.toBCF.norm_coe_le_norm k).trans_eq hx_norm
      have : StrictConvexSpace ℝ sanityStrictlyConvexC0 := strictConvexSpace_sanityStrictlyConvexC0
      have hSplus : S (x + (1 / 2 : ℝ) • sanityC0Basis n) ∈
          Metric.closedBall (0 : sanityStrictlyConvexC0) ‖S‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact (S.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hplus (norm_nonneg S)).trans_eq (mul_one _))
      have hSminus : S (x - (1 / 2 : ℝ) • sanityC0Basis n) ∈
          Metric.closedBall (0 : sanityStrictlyConvexC0) ‖S‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact (S.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hminus (norm_nonneg S)).trans_eq (mul_one _))
      have hext : S x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : sanityStrictlyConvexC0) ‖S‖) := by
        have hsub := (strictConvex_closedBall ℝ (0 : sanityStrictlyConvexC0) ‖S‖).sdiff_interior_subset_extremePoints
        refine hsub ⟨?_, ?_⟩
        · simp [Metric.mem_closedBall, hSx_norm]
        · rw [interior_closedBall (0 : sanityStrictlyConvexC0) hS_pos.ne', Metric.mem_ball,
            dist_zero_right, hSx_norm]
          exact lt_irrefl _
      have hmid : S x ∈ openSegment ℝ (S (x + (1 / 2 : ℝ) • sanityC0Basis n))
          (S (x - (1 / 2 : ℝ) • sanityC0Basis n)) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, add_halves 1, ?_⟩
        have h1 : S (x + (1 / 2 : ℝ) • sanityC0Basis n) =
            S x + (1 / 2 : ℝ) • S (sanityC0Basis n) := by
          rw [map_add, S.map_smul_of_tower]
        have h2 : S (x - (1 / 2 : ℝ) • sanityC0Basis n) =
            S x - (1 / 2 : ℝ) • S (sanityC0Basis n) := by
          rw [map_sub, S.map_smul_of_tower]
        rw [h1, h2, smul_add, smul_sub]
        module
      have hEq := hext.2 hSplus hSminus hmid
      have hSn : (1 / 2 : ℝ) • S (sanityC0Basis n) = 0 := by
        have h1 : S (x + (1 / 2 : ℝ) • sanityC0Basis n) =
            S x + (1 / 2 : ℝ) • S (sanityC0Basis n) := by
          rw [map_add, S.map_smul_of_tower]
        rw [h1] at hEq
        have hsub := congrArg (· - S x) hEq
        simpa [add_sub_cancel_left] using hsub
      exact ⟨n, (smul_eq_zero.mp hSn).resolve_left (by norm_num)⟩
  obtain ⟨n, hn0⟩ := hS_vanish
  have hge : (1 : ℝ) ≤ ‖S - J‖ := by
    calc (1 : ℝ) ≤ ‖J (sanityC0Basis n)‖ := hJ_basis n
      _ = ‖-(J (sanityC0Basis n))‖ := (norm_neg _).symm
      _ = ‖(S - J) (sanityC0Basis n)‖ := by simp [hn0]
      _ ≤ ‖S - J‖ * ‖sanityC0Basis n‖ := (S - J).le_opNorm _
      _ = ‖S - J‖ := by rw [norm_sanityC0Basis n, mul_one]
  linarith

theorem sanity_isExplicitOpT0_pos :
    ∃ T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2), IsExplicitOpT0 T₀ :=
  ⟨sanityT0, sanityT0_isExplicit⟩

theorem sanity_isExplicitOpT0_neg :
    ¬ IsExplicitOpT0 (0 : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) (h0 (fourierLp (T := (1 : ℝ)) 1 0))
  change (0 : ℂ) = ∫ t : CircleT, (fourierLp (T := (1 : ℝ)) 1 0 : CircleT → ℂ) t ∂circleMeasure at h1
  have h2 : ∫ t : CircleT, (fourierLp (T := (1 : ℝ)) 1 0 : CircleT → ℂ) t ∂circleMeasure = 1 := by
    have hfc := fourierCoeff_fourierLp_eq 1 0 0
    simpa [fourierCoeff] using hfc
  rw [h2] at h1
  exact zero_ne_one h1

/-! ### Hypothesis-satisfiability witnesses -/

theorem witness_rank_eq_one_of_attainsNorm_extremePoint :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
      (T : HardyQuotient →L[ℂ] F) (_ : ‖T‖ = 1) (x : HardyQuotient)
      (_ : ‖x‖ = 1) (_ : ‖T x‖ = 1)
      (_ : T x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : F) 1)), True := by
  have : StrictConvexSpace ℝ ℂ := strictConvexSpace_complex
  have hext : sanityA sanityU ∈ Set.extremePoints ℝ (Metric.closedBall (0 : ℂ) 1) := by
    have hsub := (strictConvex_closedBall ℝ (0 : ℂ) 1).sdiff_interior_subset_extremePoints
    refine hsub ⟨?_, ?_⟩
    · simp [Metric.mem_closedBall, sanityA_U]
    · rw [interior_closedBall (0 : ℂ) one_ne_zero, Metric.mem_ball, dist_zero_right,
        sanityA_U, norm_one]
      exact lt_irrefl 1
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance, sanityA, norm_sanityA,
    sanityU, norm_sanityU, by rw [sanityA_U, norm_one], hext, trivial⟩

theorem witness_rank_le_one_of_mem_NA_strictConvex :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
      (_ : StrictConvexSpace ℝ F) (T : HardyQuotient →L[ℂ] F)
      (_ : T ∈ NA HardyQuotient F), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, strictConvexSpace_complex, sanityA,
    ⟨sanityU, norm_sanityU, by rw [sanityA_U, norm_one, norm_sanityA]⟩, trivial⟩

theorem witness_not_dense_NA_strictConvex :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
      (_ : StrictConvexSpace ℝ F) (_ : 2 ≤ Module.rank ℂ F), True := by
  have hdim : 2 ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [(WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).rank_eq, rank_fin_fun]
    norm_num
  exact ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance,
    strictConvexSpace_euclideanTwo, hdim, trivial⟩

theorem witness_not_hasPropertyB_strictConvex :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
      (_ : StrictConvexSpace ℝ F) (_ : 2 ≤ Module.rank ℂ F), True :=
  witness_not_dense_NA_strictConvex

theorem witness_not_mem_closure_NA_of_finite_rank_ge_two :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
      (_ : StrictConvexSpace ℝ F) (T : HardyQuotient →L[ℂ] F)
      (_ : FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
      (_ : 2 ≤ Module.rank ℂ (LinearMap.range T.toLinearMap)), True := by
  have htop : LinearMap.range sanityT0.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine ⟨v 0 • sanityU + v 1 • sanityV, ?_⟩
    change sanityT0 (v 0 • sanityU + v 1 • sanityV) = v
    ext i
    fin_cases i
    · simp [sanityT0, sanityA_U, sanityA_V]
    · simp [sanityT0, sanityB_U, sanityB_V]
  have hdim : 2 ≤ Module.rank ℂ (LinearMap.range sanityT0.toLinearMap) := by
    rw [htop, rank_top, (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).rank_eq, rank_fin_fun]
    norm_num
  have : FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2)) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm
  exact ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance,
    strictConvexSpace_euclideanTwo, sanityT0, inferInstance, hdim, trivial⟩

theorem witness_not_hasPropertyB_piLp :
    ∃ (n : ℕ) (_ : 2 ≤ n) (p : ENNReal) (_ : Fact (1 ≤ p)) (_ : 1 < p) (_ : p < ⊤), True :=
  ⟨2, le_rfl, 2, ⟨by norm_num⟩, by norm_num, by norm_num, trivial⟩

theorem witness_exists_rank_two_not_mem_closure_NA_of_open_extremePoints :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : CompleteSpace F)
      (_ : 2 ≤ Module.rank ℂ F) (U : Set (Metric.sphere (0 : F) 1))
      (_ : IsOpen U) (_ : U.Nonempty)
      (_ : ((↑) '' U : Set F) ⊆ Set.extremePoints ℝ (Metric.closedBall (0 : F) 1)), True := by
  have : StrictConvexSpace ℝ (EuclideanSpace ℂ (Fin 2)) := strictConvexSpace_euclideanTwo
  have hdim : 2 ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 2)) := by
    rw [(WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).rank_eq, rank_fin_fun]
    norm_num
  have hne : (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).Nonempty :=
    ⟨⟨WithLp.toLp 2 ![(1 : ℂ), 0], by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩, Set.mem_univ _⟩
  have hext : ((↑) '' (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :
      Set (EuclideanSpace ℂ (Fin 2))) ⊆
      Set.extremePoints ℝ (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
    rintro _ ⟨⟨v, hv⟩, _, rfl⟩
    have hnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    have hsub := (strictConvex_closedBall ℝ (0 : EuclideanSpace ℂ (Fin 2)) 1).sdiff_interior_subset_extremePoints
    refine hsub ⟨?_, ?_⟩
    · simp [Metric.mem_closedBall, hnorm]
    · rw [interior_closedBall (0 : EuclideanSpace ℂ (Fin 2)) one_ne_zero,
        Metric.mem_ball, dist_zero_right, hnorm]
      exact lt_irrefl 1
  exact ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance,
    hdim, Set.univ, isOpen_univ, hne, hext, trivial⟩

theorem witness_norm_explicitOpT0 :
    ∃ (T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) (_ : IsExplicitOpT0 T₀), True :=
  ⟨sanityT0, sanityT0_isExplicit, trivial⟩

theorem witness_infDist_explicitOpT0_NA_eq_one :
    ∃ (T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) (_ : IsExplicitOpT0 T₀), True :=
  ⟨sanityT0, sanityT0_isExplicit, trivial⟩

end ComplexHardyQuotient.Sanity
