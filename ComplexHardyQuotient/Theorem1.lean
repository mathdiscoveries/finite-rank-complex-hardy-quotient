/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ComplexHardyQuotient.L1Attainment
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

set_option autoImplicit false

/-!
# Theorem 1: Norm-Attaining Operators Sending a Unit Vector to an Extreme Point Have Rank One

Self-contained pure-kernel proof of `rank_eq_one_of_attainsNorm_extremePoint` (`T1`):
1. For any measurable set `E ⊆ 𝕋` with `m(E) > 0`, the image `Q(L¹(E))` is dense in `X = L¹(𝕋)/H¹₀`,
   proved via the explicit analytic multipliers `H_{N,s} = 1 - exp(s P_N) ∈ H¹₀` and induction on
   negative powers `Q(e_{-n})`.
2. Given `‖T‖ = 1`, `‖x‖ = 1`, `‖T x‖ = 1`, and `y = T x ∈ ext(B_F)`:
   lift `x` to a minimal `L¹` representative `g` (`‖g‖₁ = 1`, from `exists_minimal_L1_rep`),
   deduce `T(Q(1_A g)) = (∫_A |g|) • y` from extremality, extend by simple-function approximation
   and dominated convergence to `T(Q(L¹(E))) ⊆ ℂ y` for `E = {g ≠ 0}`, and conclude by density of
   `Q(L¹(E))` and closedness of `ℂ y` that `range T = ℂ y` has rank `1`.
-/

@[expose] public section

namespace ComplexHardyQuotient

open MeasureTheory AddCircle Filter Topology

/-! ### Reusable algebraic and analytic helpers -/

lemma rank_span_singleton_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    {y : V} (hy : y ≠ 0) :
    Module.rank ℂ (Submodule.span ℂ ({y} : Set V)) = 1 := by
  let e : ℂ →ₗ[ℂ] Submodule.span ℂ ({y} : Set V) :=
    { toFun := fun c => ⟨c • y, Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton y))⟩
      map_add' := fun a b => by apply Subtype.ext; exact add_smul a b y
      map_smul' := fun a b => by apply Subtype.ext; exact mul_smul a b y }
  have hbij : Function.Bijective e := by
    constructor
    · intro a b hab
      have h1 : (a - b) • y = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact congrArg Subtype.val hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hy)
    · rintro ⟨v, hv⟩
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      exact ⟨c, rfl⟩
  have hlift := (LinearEquiv.ofBijective e hbij).lift_rank_eq
  rw [Module.rank_self] at hlift
  simpa using hlift.symm

lemma fourierCoeff_eq_CLM_toLp (f : C(CircleT, ℂ)) (n : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (f : CircleT → ℂ) n =
      fourierCoeffCLM n (ContinuousMap.toLp 1 circleMeasure ℂ f) :=
  (congrFun (fourierCoeff_congr_ae
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure f)) n).symm

lemma fourierCoeff_sum_C {ι : Type*} (s : Finset ι) (F : ι → C(CircleT, ℂ)) (n : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (⇑(∑ i ∈ s, F i)) n =
      ∑ i ∈ s, fourierCoeff (T := (1 : ℝ)) (F i) n := by
  rw [fourierCoeff_eq_CLM_toLp (∑ i ∈ s, F i) n, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => (fourierCoeff_eq_CLM_toLp (F i) n).symm

lemma fourierCoeff_smul_C (c : ℂ) (f : C(CircleT, ℂ)) (n : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (⇑(c • f)) n = c * fourierCoeff (T := (1 : ℝ)) f n := by
  rw [fourierCoeff_eq_CLM_toLp (c • f) n, map_smul, map_smul, smul_eq_mul, ← fourierCoeff_eq_CLM_toLp]

lemma real_exp_sub_le_mul {a b M : ℝ} (hab : a ≤ b) (hbM : b ≤ M) :
    Real.exp b - Real.exp a ≤ Real.exp M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp
      hlt (Real.continuous_exp.continuousOn) (fun x _ => Real.hasDerivAt_exp x)
    have hmul : Real.exp b - Real.exp a = Real.exp c * (b - a) := by
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      exact hslope.symm
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans hbM)) (sub_nonneg.mpr hab)

lemma fourierCoeff_zero_of_all_le_zero_mul {P : C(CircleT, ℂ)}
    (hP : ∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) P n = 0)
    (k : ℕ) :
    ∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) (P ^ (k + 1)) n = 0 := by
  have hprod_le : ∀ f g : C(CircleT, ℂ),
      (∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) f n = 0) →
      (∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) g n = 0) →
      ∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) (f * g) n = 0 := by
    intro f g hf hg n hn
    let f₁ : L1Circle := ContinuousMap.toLp 1 circleMeasure ℂ f
    let g₁ : L1Circle := ContinuousMap.toLp 1 circleMeasure ℂ g
    have hmean_pos : ∀ h : C(CircleT, ℂ),
        (∀ m : ℤ, m ≤ 0 → fourierCoeff (T := (1 : ℝ)) h m = 0) → ∀ N : ℕ,
        fejerMean N (ContinuousMap.toLp 1 circleMeasure ℂ h) =
          ∑ j ∈ Finset.filter (fun j : ℤ => 0 < j) (Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            (fejerWeight N j * fourierCoeff (T := (1 : ℝ)) h j) • fourier (T := (1 : ℝ)) j := by
      intro h hh N
      ext t
      simp only [fejerMean_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.filter_subset (fun j : ℤ => 0 < j) _)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [congrFun (fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure h)) j]
      · intro j hj hjn
        simp only [Finset.mem_filter, not_and, not_lt] at hjn
        rw [congrFun (fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure h)) j,
          hh j (hjn hj), mul_zero, zero_mul]
    have hprod0 : ∀ N : ℕ, fourierCoeff (T := (1 : ℝ)) (fejerMean N f₁ * fejerMean N g₁) n = 0 := by
      intro N
      rw [hmean_pos f hf N, hmean_pos g hg N, Finset.sum_mul, fourierCoeff_sum_C]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mul_sum, fourierCoeff_sum_C]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hmul : ((fejerWeight N j * fourierCoeff (T := (1 : ℝ)) f j) • fourier (T := (1 : ℝ)) j) *
          ((fejerWeight N l * fourierCoeff (T := (1 : ℝ)) g l) • fourier (T := (1 : ℝ)) l) =
          ((fejerWeight N j * fourierCoeff (T := (1 : ℝ)) f j) *
            (fejerWeight N l * fourierCoeff (T := (1 : ℝ)) g l)) • fourier (T := (1 : ℝ)) (j + l) := by
        ext t
        simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
        rw [← fourier_one_mul j l t]; ring
      rw [hmul, fourierCoeff_smul_C, fourierCoeff_fourier_one]
      have hne : j + l ≠ n := by
        have hj' := (Finset.mem_filter.mp hj).2
        have hl' := (Finset.mem_filter.mp hl).2
        omega
      simp [hne]
    have hbound : ∀ N : ℕ, 0 < N →
        ‖fourierCoeff (T := (1 : ℝ)) (f * g) n‖ ≤
          ‖f‖ * ‖g₁ - fejerMeanLp N g₁‖ + ‖g‖ * ‖f₁ - fejerMeanLp N f₁‖ := by
      intro N hN
      rw [← sub_zero (fourierCoeff (T := (1 : ℝ)) (f * g) n), ← hprod0 N]
      have hsub : fourierCoeff (T := (1 : ℝ)) (f * g) n -
          fourierCoeff (T := (1 : ℝ)) (fejerMean N f₁ * fejerMean N g₁) n =
          ∫ t : CircleT, fourier (T := (1 : ℝ)) (-n) t *
            (f t * (g t - fejerMean N g₁ t) +
              (f t - fejerMean N f₁ t) * fejerMean N g₁ t) ∂circleMeasure := by
        simp only [fourierCoeff, smul_eq_mul, ContinuousMap.mul_apply]
        have hi1 : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-n) t * (f t * g t)) circleMeasure :=
          (Continuous.mul (fourier (T := (1 : ℝ)) (-n)).continuous
            (Continuous.mul f.continuous g.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-n) t *
            (fejerMean N f₁ t * fejerMean N g₁ t)) circleMeasure :=
          (Continuous.mul (fourier (T := (1 : ℝ)) (-n)).continuous
            (Continuous.mul (fejerMean N f₁).continuous (fejerMean N g₁).continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hi1 hi2]
        congr 1; ext t; ring
      rw [hsub]
      have hg_L1 : ∫ t : CircleT, ‖g t - fejerMean N g₁ t‖ ∂circleMeasure =
          ‖g₁ - fejerMeanLp N g₁‖ := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g₁ (fejerMeanLp N g₁),
          ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure g,
          ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerMean N g₁)] with t ht1 ht2 ht3
        rw [ht1, Pi.sub_apply]; dsimp only [g₁, fejerMeanLp]; rw [ht2, ht3]
      have hf_L1 : ∫ t : CircleT, ‖f t - fejerMean N f₁ t‖ ∂circleMeasure =
          ‖f₁ - fejerMeanLp N f₁‖ := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f₁ (fejerMeanLp N f₁),
          ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure f,
          ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerMean N f₁)] with t ht1 ht2 ht3
        rw [ht1, Pi.sub_apply]; dsimp only [f₁, fejerMeanLp]; rw [ht2, ht3]
      have hi_a : Integrable (fun t : CircleT => ‖f‖ * ‖g t - fejerMean N g₁ t‖) circleMeasure :=
        (Continuous.mul continuous_const
          (Continuous.norm (Continuous.sub g.continuous (fejerMean N g₁).continuous))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_b : Integrable (fun t : CircleT => ‖g‖ * ‖f t - fejerMean N f₁ t‖) circleMeasure :=
        (Continuous.mul continuous_const
          (Continuous.norm (Continuous.sub f.continuous (fejerMean N f₁).continuous))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ‖∫ t : CircleT, fourier (T := (1 : ℝ)) (-n) t *
              (f t * (g t - fejerMean N g₁ t) +
                (f t - fejerMean N f₁ t) * fejerMean N g₁ t) ∂circleMeasure‖
          ≤ ∫ t : CircleT, ‖fourier (T := (1 : ℝ)) (-n) t *
              (f t * (g t - fejerMean N g₁ t) +
                (f t - fejerMean N f₁ t) * fejerMean N g₁ t)‖ ∂circleMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : CircleT, (‖f‖ * ‖g t - fejerMean N g₁ t‖ +
              ‖g‖ * ‖f t - fejerMean N f₁ t‖) ∂circleMeasure := by
            refine integral_mono
              ((Continuous.norm (Continuous.mul (fourier (T := (1 : ℝ)) (-n)).continuous
                (Continuous.add (Continuous.mul f.continuous (Continuous.sub g.continuous (fejerMean N g₁).continuous))
                  (Continuous.mul (Continuous.sub f.continuous (fejerMean N f₁).continuous)
                    (fejerMean N g₁).continuous)))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (hi_a.add hi_b)
              fun t => ?_
            rw [norm_mul, norm_fourier_one, one_mul]
            calc ‖f t * (g t - fejerMean N g₁ t) + (f t - fejerMean N f₁ t) * fejerMean N g₁ t‖
                ≤ ‖f t * (g t - fejerMean N g₁ t)‖ + ‖(f t - fejerMean N f₁ t) * fejerMean N g₁ t‖ :=
                  norm_add_le _ _
              _ = ‖f t‖ * ‖g t - fejerMean N g₁ t‖ + ‖fejerMean N g₁ t‖ * ‖f t - fejerMean N f₁ t‖ := by
                  rw [norm_mul, norm_mul, mul_comm ‖f t - fejerMean N f₁ t‖]
              _ ≤ ‖f‖ * ‖g t - fejerMean N g₁ t‖ + ‖g‖ * ‖f t - fejerMean N f₁ t‖ := by
                  gcongr
                  · exact ContinuousMap.norm_coe_le_norm f t
                  · exact norm_fejerMean_le_sup hN g t
        _ = ‖f‖ * ‖g₁ - fejerMeanLp N g₁‖ + ‖g‖ * ‖f₁ - fejerMeanLp N f₁‖ := by
            rw [integral_add hi_a hi_b, integral_const_mul, integral_const_mul, hg_L1, hf_L1]
    have htend : Tendsto (fun N : ℕ => ‖f‖ * ‖g₁ - fejerMeanLp N g₁‖ + ‖g‖ * ‖f₁ - fejerMeanLp N f₁‖)
        atTop (𝓝 0) := by
      have hg0 : Tendsto (fun N => ‖g₁ - fejerMeanLp N g₁‖) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := g₁) |>.sub (tendsto_fejerMeanLp g₁)).norm
      have hf0 : Tendsto (fun N => ‖f₁ - fejerMeanLp N f₁‖) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := f₁) |>.sub (tendsto_fejerMeanLp f₁)).norm
      simpa using (hg0.const_mul ‖f‖).add (hf0.const_mul ‖g‖)
    exact norm_le_zero_iff.mp (ge_of_tendsto htend (by
      filter_upwards [eventually_gt_atTop 0] with N hN; exact hbound N hN))
  induction k with
  | zero => simpa using hP
  | succ k ih =>
      rw [pow_succ]
      exact hprod_le (P ^ (k + 1)) P ih hP

lemma exp_sub_one_mem_H1Zero {P : C(CircleT, ℂ)}
    (hP : ∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) P n = 0) :
    ContinuousMap.toLp 1 circleMeasure ℂ
      ⟨fun t => 1 - Complex.exp (P t),
        continuous_const.sub (Complex.continuous_exp.comp P.continuous)⟩ ∈ H1Zero := by
  let F : ℕ → C(CircleT, ℂ) := fun k => (- (((k + 1).factorial : ℂ)⁻¹)) • (P ^ (k + 1))
  have hsum_norm : Summable fun k => ‖F k‖ := by
    have hdom : Summable fun k : ℕ => ‖P‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      (Real.summable_pow_div_factorial ‖P‖).comp_injective Nat.succ_injective
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    simp only [F, norm_smul, norm_neg, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' P (Nat.succ_pos k)) (by positivity)
  have hEq : (⟨fun t => 1 - Complex.exp (P t),
      continuous_const.sub (Complex.continuous_exp.comp P.continuous)⟩ : C(CircleT, ℂ)) =
      ∑' k, F k := by
    ext t
    have hs1 : HasSum (fun k => F k t) ((∑' k, F k) t) :=
      (ContinuousMap.evalCLM ℂ t).hasSum (Summable.of_norm hsum_norm).hasSum
    have hs_exp : HasSum (fun k : ℕ => (P t) ^ k / (k.factorial : ℂ)) (Complex.exp (P t)) := by
      have h1 : Complex.exp (P t) = ∑' k : ℕ, (P t) ^ k / (k.factorial : ℂ) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      have hs : Summable fun k : ℕ => (P t) ^ k / (k.factorial : ℂ) := by
        refine (Real.summable_pow_div_factorial ‖P t‖).of_norm_bounded fun k => ?_
        simp [norm_pow]
      have h2 := hs.hasSum
      rwa [← h1] at h2
    have hs_tail : HasSum (fun k : ℕ => (P t) ^ (k + 1) / ((k + 1).factorial : ℂ))
        (Complex.exp (P t) - 1) := by
      have hshift := (hasSum_nat_add_iff' 1 (f := fun k => (P t) ^ k / (k.factorial : ℂ))).mpr hs_exp
      simpa using hshift
    have hs2 : HasSum (fun k => F k t) (1 - Complex.exp (P t)) := by
      have hneg := hs_tail.neg
      rw [neg_sub] at hneg
      refine hneg.congr_fun fun k => ?_
      simp [F, div_eq_inv_mul]
    exact hs2.unique hs1
  rw [hEq]
  intro n hn
  rw [congrFun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (∑' k, F k))) n]
  have ht : Tendsto (fun N => fourierCoeff (T := (1 : ℝ)) (⇑(∑ k ∈ Finset.range N, F k)) n)
      atTop (𝓝 (fourierCoeff (T := (1 : ℝ)) (⇑(∑' k, F k)) n)) := by
    have hcont : Continuous fun f : C(CircleT, ℂ) => fourierCoeff (T := (1 : ℝ)) (f : CircleT → ℂ) n := by
      rw [Metric.continuous_iff]
      intro f ε hε
      refine ⟨ε, hε, fun g hg => ?_⟩
      rw [dist_eq_norm] at hg ⊢
      exact (norm_fourierCoeff_sub_le_C g f n).trans_lt hg
    exact hcont.continuousAt.tendsto.comp (Summable.of_norm hsum_norm).hasSum.tendsto_sum_nat
  have hzero : ∀ N, fourierCoeff (T := (1 : ℝ)) (⇑(∑ k ∈ Finset.range N, F k)) n = 0 := by
    intro N
    rw [fourierCoeff_sum_C]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [F, fourierCoeff_smul_C, fourierCoeff_zero_of_all_le_zero_mul hP k n hn, mul_zero]
  simp_rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-! ### Density of `Q(L¹(E))` in `X` for every measurable `E` of positive measure -/

/-- The subspace of `L¹(𝕋)` consisting of functions vanishing a.e. outside `E`. -/
def L1Supported (E : Set CircleT) : Submodule ℂ L1Circle where
  carrier := {f | ∀ᵐ t : CircleT ∂circleMeasure, t ∉ E → (f : CircleT → ℂ) t = 0}
  zero_mem' := by
    change ∀ᵐ t : CircleT ∂circleMeasure, t ∉ E → ((0 : L1Circle) : CircleT → ℂ) t = 0
    filter_upwards [Lp.coeFn_zero ℂ 1 circleMeasure] with t ht _
    exact ht
  add_mem' {f g} hf hg := by
    change ∀ᵐ t : CircleT ∂circleMeasure, t ∉ E → ((f + g : L1Circle) : CircleT → ℂ) t = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with t ht hft hgt htE
    rw [ht, Pi.add_apply, hft htE, hgt htE, add_zero]
  smul_mem' c {f} hf := by
    change ∀ᵐ t : CircleT ∂circleMeasure, t ∉ E → ((c • f : L1Circle) : CircleT → ℂ) t = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with t ht hft htE
    rw [ht, Pi.smul_apply, hft htE, smul_zero]

/-- For any measurable `E ⊆ 𝕋` with `m(E) > 0`, `Q(L¹(E))` is dense in `X = L¹(𝕋)/H¹₀`. -/
theorem dense_quotientMap_L1Supported {E : Set CircleT} (hE : MeasurableSet E)
    (hE_pos : 0 < circleMeasure E) :
    (Submodule.map quotientMap.toLinearMap (L1Supported E)).topologicalClosure = ⊤ := by
  let M_E : Submodule ℂ HardyQuotient := Submodule.map quotientMap.toLinearMap (L1Supported E)
  have hmult : ∀ ε > 0, ∃ W : C(CircleT, ℂ),
      ContinuousMap.toLp 1 circleMeasure ℂ (1 - W) ∈ H1Zero ∧
      ∫ t in Eᶜ, ‖W t‖ ∂circleMeasure < ε := by
    intro ε hε
    let α : ℝ := (circleMeasure E).toReal
    have hα_pos : 0 < α := ENNReal.toReal_pos (ne_of_gt hE_pos) (measure_ne_top _ _)
    have hα_le : α ≤ 1 := by
      have : circleMeasure E ≤ circleMeasure Set.univ := measure_mono (Set.subset_univ E)
      simpa [α] using ENNReal.toReal_mono (measure_ne_top _ _) this
    have hind_mem : MemLp (E.indicator fun _ : CircleT => (1 : ℂ)) 1 circleMeasure :=
      (memLp_const (1 : ℂ)).indicator hE.nullMeasurableSet
    let indE : L1Circle := hind_mem.toLp (E.indicator fun _ : CircleT => (1 : ℂ))
    have hindE_ae : (indE : CircleT → ℂ) =ᵐ[circleMeasure] E.indicator fun _ => (1 : ℂ) :=
      hind_mem.coeFn_toLp
    have hindE_c0 : fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) 0 = (α : ℂ) := by
      rw [congrFun (fourierCoeff_congr_ae hindE_ae) 0]
      simp only [fourierCoeff, neg_zero, fourier_one_zero, one_smul]
      rw [integral_indicator hE, setIntegral_const, Measure.real]
      simp [α, Complex.real_smul]
    have hindE_neg : ∀ k : ℤ,
        fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) (-k) =
          star (fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) k) := by
      intro k
      rw [congrFun (fourierCoeff_congr_ae hindE_ae) (-k),
        congrFun (fourierCoeff_congr_ae hindE_ae) k]
      simp only [fourierCoeff, smul_eq_mul, neg_neg]
      have hint_k : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-k) t *
          E.indicator (fun _ => (1 : ℂ)) t) circleMeasure :=
        ((hind_mem.integrable le_rfl).bdd_mul (fourier (T := (1 : ℝ)) (-k)).continuous.aestronglyMeasurable
          (Eventually.of_forall fun t => by rw [norm_fourier_one]))
      have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_k
      rw [Complex.star_def]
      change _ = Complex.conjCLE.toContinuousLinearMap _
      rw [← hconj]
      congr 1; ext t
      change fourier (T := (1 : ℝ)) k t * E.indicator (fun _ => (1 : ℂ)) t =
        (starRingEnd ℂ) (fourier (T := (1 : ℝ)) (-k) t * E.indicator (fun _ => (1 : ℂ)) t)
      rw [map_mul, ← Complex.star_def, ← fourier_one_neg, neg_neg]
      congr 1
      by_cases ht : t ∈ E <;> simp [Set.indicator, ht]
    obtain ⟨s, hs_pos, hs_exp⟩ : ∃ s : ℝ, 0 < s ∧ Real.exp (-s * α) < ε / 2 := by
      let s₀ : ℝ := max 1 ((Real.log (2 / ε) + 1) / α)
      have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨s₀, hs₀_pos, ?_⟩
      have h1 : (Real.log (2 / ε) + 1) / α ≤ s₀ := le_max_right _ _
      have h2 : Real.log (2 / ε) + 1 ≤ s₀ * α := (div_le_iff₀ hα_pos).mp h1
      have h3 : -s₀ * α < -Real.log (2 / ε) := by linarith
      calc Real.exp (-s₀ * α) < Real.exp (-Real.log (2 / ε)) := Real.exp_lt_exp.mpr h3
        _ = (Real.exp (Real.log (2 / ε)))⁻¹ := Real.exp_neg _
        _ = (2 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / 2 := by field_simp
    let C_s : ℝ := s * Real.exp (s * (1 - α))
    have hCs_pos : 0 < C_s := mul_pos hs_pos (Real.exp_pos _)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_fejerMeanLp indE)
      (ε / (2 * C_s)) (by positivity)
    let N : ℕ := max N₀ 1
    have hN_pos : 0 < N := by omega
    have hN_dist : ‖fejerMeanLp N indE - indE‖ < ε / (2 * C_s) := by
      simpa [dist_eq_norm] using hN₀ N (le_max_left _ _)
    let q : C(CircleT, ℂ) := fejerMean N indE
    have hq_real_bounds : ∀ t : CircleT, (q t).im = 0 ∧ 0 ≤ (q t).re ∧ (q t).re ≤ 1 := by
      intro t
      have hint : q t = ∫ u : CircleT, fejerKernel N (t - u) *
          (E.indicator (fun _ => (1 : ℂ)) u) ∂circleMeasure := by
        rw [show q t = fejerMean N indE t from rfl, fejerMean_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hindE_ae] with u hu; rw [hu]
      have hmeas : Integrable (fun u => fejerKernel N (t - u) * E.indicator (fun _ => (1 : ℂ)) u)
          circleMeasure :=
        (hind_mem.integrable le_rfl).bdd_mul
          ((fejerKernel N).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (Eventually.of_forall fun u => ContinuousMap.norm_coe_le_norm (fejerKernel N) (t - u))
      have him : (q t).im = 0 := by
        rw [hint, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hmeas]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ E
        · simp [Set.indicator, hu, (fejerKernel_nonneg hN_pos (t - u)).2]
        · simp [Set.indicator, hu]
      have hre_eq : (q t).re = ∫ u : CircleT,
          E.indicator (fun u => (fejerKernel N (t - u)).re) u ∂circleMeasure := by
        rw [hint, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hmeas]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ E <;> simp [Set.indicator, hu]
      have hre_nonneg : 0 ≤ (q t).re := by
        rw [hre_eq]
        refine integral_nonneg fun u => ?_
        by_cases hu : u ∈ E
        · rw [Set.indicator_of_mem hu]; exact (fejerKernel_nonneg hN_pos (t - u)).1
        · rw [Set.indicator_of_notMem hu]
          exact le_rfl
      have hre_le1 : (q t).re ≤ 1 := by
        rw [hre_eq]
        calc ∫ u : CircleT, E.indicator (fun u => (fejerKernel N (t - u)).re) u ∂circleMeasure
            ≤ ∫ u : CircleT, ‖fejerKernel N (t - u)‖ ∂circleMeasure := by
              refine integral_mono_ae
                ((Complex.continuous_re.comp ((fejerKernel N).continuous.comp
                  (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _) |>.indicator hE)
                (((fejerKernel N).continuous.comp (continuous_const.sub continuous_id)).norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (Eventually.of_forall fun u => ?_)
              dsimp only
              rw [norm_fejerKernel_eq_re hN_pos]
              by_cases hu : u ∈ E
              · rw [Set.indicator_of_mem hu]
              · rw [Set.indicator_of_notMem hu]; exact (fejerKernel_nonneg hN_pos (t - u)).1
          _ = 1 := by
              have hfejer_neg : ∀ v : CircleT, fejerKernel N (-v) = fejerKernel N v := by
                intro v
                have h1 : fejerKernel N (-v) = star (fejerKernel N v) := by
                  simp only [fejerKernel_apply, star_sum, star_mul']
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hre : star (fejerWeight N k) = fejerWeight N k := by
                    unfold fejerWeight; split_ifs <;> simp
                  rw [hre, ← fourier_one_neg]
                  have hfou : fourier (T := (1 : ℝ)) k (-v) = fourier (T := (1 : ℝ)) (-k) v := by
                    rw [fourier_apply, fourier_apply, smul_neg, neg_smul]
                  rw [hfou, mul_comm]
                rw [h1]
                exact Complex.ext (by simp) (by simp [(fejerKernel_nonneg hN_pos v).2])
              have heq : (fun u : CircleT => ‖fejerKernel N (t - u)‖) =
                  fun u => ‖fejerKernel N (u - t)‖ := by
                ext u
                rw [show t - u = -(u - t) from (neg_sub u t).symm, hfejer_neg]
              rw [heq, integral_sub_right_eq_self (fun u => ‖fejerKernel N u‖) t,
                integral_norm_fejerKernel hN_pos]
      exact ⟨him, hre_nonneg, hre_le1⟩
    let P_N : C(CircleT, ℂ) :=
      ∑ k ∈ Finset.Ico 1 N,
        ((2 : ℂ) * fejerWeight N (k : ℤ) * fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) (k : ℤ)) •
          fourier (T := (1 : ℝ)) (k : ℤ)
    have hPN_van : ∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) P_N n = 0 := by
      intro n hn
      dsimp only [P_N]
      rw [fourierCoeff_sum_C]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [fourierCoeff_smul_C, fourierCoeff_fourier_one]
      have hne : (k : ℤ) ≠ n := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hne]
    have hPN_re : ∀ t : CircleT, (P_N t).re = (q t).re - α := by
      intro t
      have hsplit : q t = (α : ℂ) +
          ∑ k ∈ Finset.Ico 1 N,
            (fejerWeight N (k : ℤ) * fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) (k : ℤ) *
              fourier (T := (1 : ℝ)) (k : ℤ) t +
             star (fejerWeight N (k : ℤ) * fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) (k : ℤ) *
              fourier (T := (1 : ℝ)) (k : ℤ) t)) := by
        have hIoo : Finset.Ioo (-(N : ℤ)) (N : ℤ) =
            insert (0 : ℤ)
              ((Finset.Ico 1 N).image (fun k : ℕ => (k : ℤ)) ∪
                (Finset.Ico 1 N).image (fun k : ℕ => -(k : ℤ))) := by
          ext m
          simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_Ico]
          constructor
          · intro hm
            rcases lt_trichotomy m 0 with hlt | rfl | hgt
            · right; right; exact ⟨m.natAbs, by omega, by omega⟩
            · left; rfl
            · right; left; exact ⟨m.toNat, by omega, by omega⟩
          · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
        rw [show q t = fejerMean N indE t from rfl, fejerMean_apply, hIoo]
        rw [Finset.sum_insert (by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or, not_exists, not_and]
          constructor <;> intro k hk <;> omega)]
        rw [Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro m hm1 hm2
          simp only [Finset.mem_image, Finset.mem_Ico] at hm1 hm2
          obtain ⟨k₁, hk₁, rfl⟩ := hm1
          obtain ⟨k₂, hk₂, hk12⟩ := hm2
          omega)]
        have h0term : fejerWeight N 0 * fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) 0 *
            fourier (T := (1 : ℝ)) 0 t = (α : ℂ) := by
          have hN0 : N ≠ 0 := ne_of_gt hN_pos
          simp [fejerWeight, hN_pos, hN0, hindE_c0]
        rw [h0term,
          Finset.sum_image (g := fun k : ℕ => (k : ℤ)) (fun a _ b _ h => Nat.cast_injective h),
          Finset.sum_image (g := fun k : ℕ => -(k : ℤ)) (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h)),
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hw : fejerWeight N (-(k : ℤ)) = star (fejerWeight N (k : ℤ)) := by
          unfold fejerWeight
          simp only [Int.natAbs_neg]
          split_ifs <;> simp
        rw [hw, hindE_neg (k : ℤ), fourier_one_neg]
        simp only [star_mul', mul_assoc]
      have hre_q : (q t).re = α + (P_N t).re := by
        have := congrArg Complex.re hsplit
        simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum, P_N, ContinuousMap.coe_sum,
          ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [this]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        set z : ℂ := fejerWeight N (k : ℤ) *
          fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) (k : ℤ) *
          fourier (T := (1 : ℝ)) (k : ℤ) t
        have hz2 : (2 : ℂ) * fejerWeight N (k : ℤ) *
            fourierCoeff (T := (1 : ℝ)) (indE : CircleT → ℂ) (k : ℤ) *
            fourier (T := (1 : ℝ)) (k : ℤ) t = 2 * z := by
          dsimp only [z]; ring
        rw [hz2]
        simp only [Complex.star_def, Complex.conj_re, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat]
        ring
      linarith
    let sPN : C(CircleT, ℂ) := ((s : ℂ) • P_N)
    have hsPN_van : ∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) sPN n = 0 := by
      intro n hn
      dsimp only [sPN]
      rw [fourierCoeff_smul_C, hPN_van n hn, mul_zero]
    let W : C(CircleT, ℂ) :=
      ⟨fun t => Complex.exp (sPN t), Complex.continuous_exp.comp sPN.continuous⟩
    have h1subW : ContinuousMap.toLp 1 circleMeasure ℂ (1 - W) ∈ H1Zero := by
      have hEq : (1 - W : C(CircleT, ℂ)) =
          ⟨fun t => 1 - Complex.exp (sPN t),
            continuous_const.sub (Complex.continuous_exp.comp sPN.continuous)⟩ := by
        ext t; rfl
      rw [hEq]
      exact exp_sub_one_mem_H1Zero hsPN_van
    have hW_norm : ∀ t : CircleT, ‖W t‖ ≤ Real.exp (-s * α) + C_s * (q t).re := by
      intro t
      have hre : (sPN t).re = s * ((q t).re - α) := by
        simp only [sPN, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hPN_re t]
      rw [show ‖W t‖ = Real.exp (sPN t).re from Complex.norm_exp (sPN t), hre]
      have hq_bounds := hq_real_bounds t
      have hle := real_exp_sub_le_mul (a := -s * α) (b := s * ((q t).re - α)) (M := s * (1 - α))
        (by nlinarith [hs_pos, hq_bounds.2.1]) (by nlinarith [hs_pos, hq_bounds.2.2])
      have hdiff : s * ((q t).re - α) - (-s * α) = s * (q t).re := by ring
      rw [hdiff] at hle
      dsimp only [C_s]
      linarith
    have hint_Ec : ∫ t in Eᶜ, ‖W t‖ ∂circleMeasure < ε := by
      have hq_int : ∫ t in Eᶜ, (q t).re ∂circleMeasure ≤ ‖fejerMeanLp N indE - indE‖ := by
        calc ∫ t in Eᶜ, (q t).re ∂circleMeasure
            ≤ ∫ t in Eᶜ, ‖(fejerMeanLp N indE : CircleT → ℂ) t - (indE : CircleT → ℂ) t‖
                ∂circleMeasure := by
              refine setIntegral_mono_ae_restrict
                ((Complex.continuous_re.comp q.continuous).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn
                (((Lp.memLp (fejerMeanLp N indE)).integrable le_rfl).sub
                  ((Lp.memLp indE).integrable le_rfl)).norm.integrableOn ?_
              filter_upwards [ae_restrict_mem hE.compl,
                ae_restrict_of_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure q),
                ae_restrict_of_ae hindE_ae] with t htEc htq hti
              have hq_eq : (fejerMeanLp N indE : CircleT → ℂ) t = q t := by
                dsimp only [fejerMeanLp]
                exact htq
              rw [hq_eq, hti, Set.indicator_of_notMem htEc, sub_zero]
              have hqb := hq_real_bounds t
              have hnorm_q : ‖q t‖ = (q t).re := by
                have hqC : q t = ((q t).re : ℂ) := Complex.ext rfl hqb.1
                conv_lhs => rw [hqC]
                rw [Complex.norm_real, Real.norm_of_nonneg hqb.2.1]
              rw [hnorm_q]
          _ ≤ ∫ t : CircleT, ‖(fejerMeanLp N indE : CircleT → ℂ) t - (indE : CircleT → ℂ) t‖
                ∂circleMeasure :=
              setIntegral_le_integral
                (((Lp.memLp (fejerMeanLp N indE)).integrable le_rfl).sub
                  ((Lp.memLp indE).integrable le_rfl)).norm
                (Eventually.of_forall fun _ => norm_nonneg _)
          _ = ‖fejerMeanLp N indE - indE‖ := by
              rw [L1.norm_eq_integral_norm]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (fejerMeanLp N indE) indE] with t ht
              rw [ht, Pi.sub_apply]
      have hEc_le1 : (circleMeasure Eᶜ).toReal ≤ 1 := by
        have : circleMeasure Eᶜ ≤ circleMeasure Set.univ := measure_mono (Set.subset_univ _)
        simpa using ENNReal.toReal_mono (measure_ne_top _ _) this
      have hi_const : IntegrableOn (fun _ : CircleT => Real.exp (-s * α)) Eᶜ circleMeasure :=
        (integrable_const _).integrableOn
      have hi_q : IntegrableOn (fun t : CircleT => C_s * (q t).re) Eᶜ circleMeasure :=
        ((Continuous.mul continuous_const (Complex.continuous_re.comp q.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      calc ∫ t in Eᶜ, ‖W t‖ ∂circleMeasure
          ≤ ∫ t in Eᶜ, (Real.exp (-s * α) + C_s * (q t).re) ∂circleMeasure :=
            setIntegral_mono_on
              (W.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
              (hi_const.add hi_q)
              hE.compl (fun t _ => hW_norm t)
        _ = (∫ _t in Eᶜ, Real.exp (-s * α) ∂circleMeasure) +
              C_s * (∫ t in Eᶜ, (q t).re ∂circleMeasure) := by
            rw [integral_add hi_const hi_q, integral_const_mul]
        _ = (circleMeasure Eᶜ).toReal * Real.exp (-s * α) +
              C_s * (∫ t in Eᶜ, (q t).re ∂circleMeasure) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ 1 * Real.exp (-s * α) + C_s * ‖fejerMeanLp N indE - indE‖ := by
            gcongr
        _ < ε / 2 + C_s * (ε / (2 * C_s)) := by
            rw [one_mul]
            exact add_lt_add hs_exp (mul_lt_mul_of_pos_left hN_dist hCs_pos)
        _ = ε := by
            have hCs_ne : C_s ≠ 0 := ne_of_gt hCs_pos
            field_simp [hCs_ne]; ring
    exact ⟨W, h1subW, hint_Ec⟩
  have hneg_mem : ∀ n : ℕ, quotientMap (fourierLp1 1 (-(n : ℤ))) ∈ M_E.topologicalClosure := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        change quotientMap (fourierLp1 1 (-(n : ℤ))) ∈ closure (M_E : Set HardyQuotient)
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨W, h1subW, hW_Ec⟩ := hmult (ε / 2) (half_pos hε)
        let H : C(CircleT, ℂ) := 1 - W
        let R_Lp : L1Circle :=
          ∑ k ∈ Finset.Icc 1 n,
            (fourierCoeff (T := (1 : ℝ)) H (k : ℤ)) • fourierLp1 1 ((k : ℤ) - (n : ℤ))
        have hR_mem : quotientMap R_Lp ∈ M_E.topologicalClosure := by
          rw [map_sum]
          refine Submodule.sum_mem _ fun k hk => ?_
          rw [map_smul]
          refine Submodule.smul_mem _ _ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
          have hlt : n - k < n := by omega
          have heq : (k : ℤ) - (n : ℤ) = -((n - k : ℕ) : ℤ) := by omega
          rw [heq]
          exact ih (n - k) hlt
        let fnH_Lp : L1Circle :=
          ContinuousMap.toLp 1 circleMeasure ℂ (fourier (T := (1 : ℝ)) (-(n : ℤ)) * H)
        have hD_mem : fnH_Lp - R_Lp ∈ H1Zero := by
          intro m hm
          have hsub_fc : fourierCoeff (T := (1 : ℝ)) ((fnH_Lp - R_Lp : L1Circle) : CircleT → ℂ) m =
              fourierCoeff (T := (1 : ℝ)) (fnH_Lp : CircleT → ℂ) m -
                fourierCoeff (T := (1 : ℝ)) (R_Lp : CircleT → ℂ) m :=
            map_sub (fourierCoeffCLM m) fnH_Lp R_Lp
          rw [hsub_fc]
          have hfnH_fc : fourierCoeff (T := (1 : ℝ)) (fnH_Lp : CircleT → ℂ) m =
              fourierCoeff (T := (1 : ℝ)) H (m + (n : ℤ)) := by
            rw [congrFun (fourierCoeff_congr_ae
              (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure _)) m]
            simp only [fourierCoeff, ContinuousMap.mul_apply, smul_eq_mul]
            congr 1; ext t
            have hmul : fourier (T := (1 : ℝ)) (-m) t * fourier (T := (1 : ℝ)) (-(n : ℤ)) t =
                fourier (T := (1 : ℝ)) (-(m + (n : ℤ))) t := by
              rw [fourier_one_mul, show -m + -(n : ℤ) = -(m + (n : ℤ)) by ring]
            rw [← mul_assoc, hmul]
          have hR_fc : fourierCoeff (T := (1 : ℝ)) (R_Lp : CircleT → ℂ) m =
              ∑ k ∈ Finset.Icc 1 n,
                fourierCoeff (T := (1 : ℝ)) H (k : ℤ) *
                  (if (k : ℤ) - (n : ℤ) = m then (1 : ℂ) else 0) := by
            change fourierCoeffCLM m R_Lp = _
            simp only [R_Lp, map_sum, map_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [fourierCoeffCLM_apply, fourierCoeff_fourierLp1]
          rw [hfnH_fc, hR_fc]
          by_cases hmn : m + (n : ℤ) ≤ 0
          · have hH0 : fourierCoeff (T := (1 : ℝ)) H (m + (n : ℤ)) = 0 := by
              rw [← congrFun (fourierCoeff_congr_ae
                (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure H)) (m + (n : ℤ))]
              exact h1subW (m + (n : ℤ)) hmn
            have hR0 : ∑ k ∈ Finset.Icc 1 n,
                fourierCoeff (T := (1 : ℝ)) H (k : ℤ) *
                  (if (k : ℤ) - (n : ℤ) = m then (1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hne : (k : ℤ) - (n : ℤ) ≠ m := by have := (Finset.mem_Icc.mp hk).1; omega
              simp [hne]
            rw [hH0, hR0, sub_zero]
          · have hpos : 0 < m + (n : ℤ) := by omega
            let k₀ : ℕ := (m + (n : ℤ)).toNat
            have hk₀_eq : (k₀ : ℤ) = m + (n : ℤ) := by omega
            have hk₀_mem : k₀ ∈ Finset.Icc 1 n := by
              simp only [Finset.mem_Icc]; omega
            rw [Finset.sum_eq_single k₀]
            · simp [hk₀_eq]
            · intro k _ hkk
              have hne : (k : ℤ) - (n : ℤ) ≠ m := by omega
              simp [hne]
            · intro h; exact absurd hk₀_mem h
        let fW : CircleT → ℂ := fun t => fourier (T := (1 : ℝ)) (-(n : ℤ)) t * W t
        have hfW_cont : Continuous fW := (fourier (T := (1 : ℝ)) (-(n : ℤ))).continuous.mul W.continuous
        have hfW_mem1 : MemLp fW 1 circleMeasure :=
          memLp_one_iff_integrable.mpr
            (hfW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        let fWE_Lp : L1Circle := (hfW_mem1.indicator hE.nullMeasurableSet).toLp (E.indicator fW)
        let fWEc_Lp : L1Circle := (hfW_mem1.indicator hE.compl.nullMeasurableSet).toLp (Eᶜ.indicator fW)
        have hfWE_mem : fWE_Lp ∈ L1Supported E := by
          change ∀ᵐ t : CircleT ∂circleMeasure, t ∉ E → (fWE_Lp : CircleT → ℂ) t = 0
          filter_upwards [(hfW_mem1.indicator hE.nullMeasurableSet).coeFn_toLp] with t ht htE
          dsimp only [fWE_Lp] at ht ⊢
          rw [ht, Set.indicator_of_notMem htE]
        have hfW_sum : fourierLp1 1 (-(n : ℤ)) - fnH_Lp = fWE_Lp + fWEc_Lp := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (fourierLp1 1 (-(n : ℤ))) fnH_Lp,
            Lp.coeFn_add fWE_Lp fWEc_Lp,
            fourierLp1_coeFn 1 (-(n : ℤ)),
            ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fourier (T := (1 : ℝ)) (-(n : ℤ)) * H),
            (hfW_mem1.indicator hE.nullMeasurableSet).coeFn_toLp,
            (hfW_mem1.indicator hE.compl.nullMeasurableSet).coeFn_toLp] with t ht1 ht2 ht3 ht4 ht5 ht6
          rw [ht1, Pi.sub_apply, ht2, Pi.add_apply, ht3]
          dsimp only [fnH_Lp, fWE_Lp, fWEc_Lp] at ht4 ht5 ht6 ⊢
          rw [ht4, ht5, ht6]
          simp only [H, fW, ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply]
          by_cases htE : t ∈ E
          · simp [Set.indicator_of_mem htE, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr htE)]
            ring
          · simp [Set.indicator_of_notMem htE, Set.indicator_of_mem (Set.mem_compl htE)]
            ring
        have hq_split : quotientMap (fourierLp1 1 (-(n : ℤ))) -
            (quotientMap fWE_Lp + quotientMap R_Lp) = quotientMap fWEc_Lp := by
          have hqD : quotientMap (fnH_Lp - R_Lp) = 0 :=
            (Submodule.Quotient.mk_eq_zero H1Zero).mpr hD_mem
          have hq1 : quotientMap (fourierLp1 1 (-(n : ℤ))) - quotientMap fnH_Lp =
              quotientMap fWE_Lp + quotientMap fWEc_Lp := by
            rw [← map_sub, hfW_sum, map_add]
          rw [map_sub] at hqD
          have hq_fnH : quotientMap fnH_Lp = quotientMap R_Lp := sub_eq_zero.mp hqD
          rw [hq_fnH] at hq1
          calc quotientMap (fourierLp1 1 (-(n : ℤ))) - (quotientMap fWE_Lp + quotientMap R_Lp)
              = (quotientMap (fourierLp1 1 (-(n : ℤ))) - quotientMap R_Lp) - quotientMap fWE_Lp := by abel
            _ = quotientMap fWEc_Lp := by rw [hq1]; abel
        obtain ⟨r_approx, hr_mem, hr_dist⟩ := Metric.mem_closure_iff.mp hR_mem (ε / 2) (half_pos hε)
        refine ⟨quotientMap fWE_Lp + r_approx,
          M_E.add_mem (Submodule.mem_map_of_mem hfWE_mem) hr_mem, ?_⟩
        have hfWEc_norm : ‖fWEc_Lp‖ < ε / 2 := by
          rw [L1.norm_eq_integral_norm]
          have hae : (fun t => ‖(fWEc_Lp : CircleT → ℂ) t‖) =ᵐ[circleMeasure]
              Eᶜ.indicator (fun t => ‖W t‖) := by
            filter_upwards [(hfW_mem1.indicator hE.compl.nullMeasurableSet).coeFn_toLp] with t ht
            dsimp only [fWEc_Lp] at ht ⊢
            rw [ht]
            by_cases htEc : t ∈ Eᶜ
            · simp [Set.indicator_of_mem htEc, fW]
            · simp [Set.indicator_of_notMem htEc]
          rw [integral_congr_ae hae, integral_indicator hE.compl]
          exact hW_Ec
        calc dist (quotientMap (fourierLp1 1 (-(n : ℤ)))) (quotientMap fWE_Lp + r_approx)
            ≤ dist (quotientMap (fourierLp1 1 (-(n : ℤ)))) (quotientMap fWE_Lp + quotientMap R_Lp) +
                dist (quotientMap fWE_Lp + quotientMap R_Lp) (quotientMap fWE_Lp + r_approx) :=
              dist_triangle _ _ _
          _ = ‖quotientMap fWEc_Lp‖ + dist (quotientMap R_Lp) r_approx := by
              rw [dist_eq_norm, hq_split, dist_add_left]
          _ ≤ ‖fWEc_Lp‖ + dist (quotientMap R_Lp) r_approx := by
              gcongr; exact Submodule.Quotient.norm_mk_le H1Zero fWEc_Lp
          _ < ε / 2 + ε / 2 := add_lt_add hfWEc_norm hr_dist
          _ = ε := add_halves ε
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective H1Zero x
  let pre : Submodule ℂ L1Circle := Submodule.comap quotientMap.toLinearMap M_E.topologicalClosure
  have hpre_closed : IsClosed (pre : Set L1Circle) :=
    M_E.isClosed_topologicalClosure.preimage quotientMap.continuous
  have hspan_le : Submodule.span ℂ (Set.range (fourierLp1 1)) ≤ pre := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    change quotientMap (fourierLp1 1 m) ∈ M_E.topologicalClosure
    by_cases hm : 0 < m
    · have hq0 : quotientMap (fourierLp1 1 m) = 0 :=
        (Submodule.Quotient.mk_eq_zero H1Zero).mpr (fourierLp1_mem_H1Zero hm)
      rw [hq0]
      exact M_E.topologicalClosure.zero_mem
    · have heq : m = -((-m).toNat : ℤ) := by omega
      rw [heq]
      exact hneg_mem (-m).toNat
  have htop : (Submodule.span ℂ (Set.range (fourierLp1 1))).topologicalClosure ≤ pre :=
    Submodule.topologicalClosure_minimal _ hspan_le hpre_closed
  rw [dense_span_fourierLp1] at htop
  exact htop trivial

/-! ### Extremality step and proof of Theorem 1 -/

/-- T1 (Theorem 1). Let `F` be a complex Banach space and `T : X → F` a bounded operator with
`‖T‖ = 1`. If `‖x‖ = 1`, `‖T x‖ = 1`, and `T x` is an extreme point of `B_F`, then `T` has
rank one. -/
theorem rank_eq_one_of_attainsNorm_extremePoint
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : HardyQuotient →L[ℂ] F) (hT : ‖T‖ = 1)
    {x : HardyQuotient} (hx : ‖x‖ = 1) (hTx : ‖T x‖ = 1)
    (hext : T x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : F) 1)) :
    Module.rank ℂ (LinearMap.range T.toLinearMap) = 1 := by
  let y : F := T x
  obtain ⟨g, hqg, hg_norm⟩ := exists_minimal_L1_rep x
  rw [hx] at hg_norm
  let gm : CircleT → ℂ := (Lp.aestronglyMeasurable g).mk (g : CircleT → ℂ)
  have hgm_meas : StronglyMeasurable gm := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hgm_ae : (g : CircleT → ℂ) =ᵐ[circleMeasure] gm := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hgm_mem1 : MemLp gm 1 circleMeasure := (Lp.memLp g).ae_eq hgm_ae
  have hT_ind : ∀ (A : Set CircleT) (hA : MeasurableSet A),
      T (quotientMap ((hgm_mem1.indicator hA.nullMeasurableSet).toLp (A.indicator gm))) ∈
        Submodule.span ℂ ({y} : Set F) := by
    intro A hA
    let g1 : L1Circle := (hgm_mem1.indicator hA.nullMeasurableSet).toLp (A.indicator gm)
    let g2 : L1Circle := (hgm_mem1.indicator hA.compl.nullMeasurableSet).toLp (Aᶜ.indicator gm)
    have hg1_ae : (g1 : CircleT → ℂ) =ᵐ[circleMeasure] A.indicator gm :=
      (hgm_mem1.indicator hA.nullMeasurableSet).coeFn_toLp
    have hg2_ae : (g2 : CircleT → ℂ) =ᵐ[circleMeasure] Aᶜ.indicator gm :=
      (hgm_mem1.indicator hA.compl.nullMeasurableSet).coeFn_toLp
    have hsum_g : g1 + g2 = g := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add g1 g2, hg1_ae, hg2_ae, hgm_ae] with t ht1 ht2 ht3 ht4
      rw [ht1, Pi.add_apply, ht2, ht3, ht4]
      by_cases htA : t ∈ A
      · simp [Set.indicator_of_mem htA, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr htA)]
      · simp [Set.indicator_of_notMem htA, Set.indicator_of_mem (Set.mem_compl htA)]
    have hnorm_sum : ‖g1‖ + ‖g2‖ = 1 := by
      have hg_int : ∫ t : CircleT, ‖(g : CircleT → ℂ) t‖ ∂circleMeasure = 1 := by
        rw [← L1.norm_eq_integral_norm g, hg_norm]
      rw [L1.norm_eq_integral_norm g1, L1.norm_eq_integral_norm g2,
        ← integral_add ((Lp.memLp g1).integrable le_rfl).norm ((Lp.memLp g2).integrable le_rfl).norm]
      refine (integral_congr_ae ?_).trans hg_int
      filter_upwards [hg1_ae, hg2_ae, hgm_ae] with t ht1 ht2 ht3
      rw [ht1, ht2, ht3]
      by_cases htA : t ∈ A
      · simp [Set.indicator_of_mem htA, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr htA)]
      · simp [Set.indicator_of_notMem htA, Set.indicator_of_mem (Set.mem_compl htA)]
    by_cases h1 : ‖g1‖ = 0
    · have hg1_zero : g1 = 0 := norm_eq_zero.mp h1
      rw [show (hgm_mem1.indicator hA.nullMeasurableSet).toLp (A.indicator gm) = g1 from rfl,
        hg1_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    · by_cases h2 : ‖g2‖ = 0
      · have hg2_zero : g2 = 0 := norm_eq_zero.mp h2
        rw [hg2_zero, add_zero] at hsum_g
        rw [show (hgm_mem1.indicator hA.nullMeasurableSet).toLp (A.indicator gm) = g1 from rfl,
          hsum_g, hqg]
        exact Submodule.subset_span (Set.mem_singleton y)
      · have h1pos : 0 < ‖g1‖ := lt_of_le_of_ne (norm_nonneg g1) (Ne.symm h1)
        have h2pos : 0 < ‖g2‖ := lt_of_le_of_ne (norm_nonneg g2) (Ne.symm h2)
        let u1 : F := ‖g1‖⁻¹ • T (quotientMap g1)
        let u2 : F := ‖g2‖⁻¹ • T (quotientMap g2)
        have hu1_ball : u1 ∈ Metric.closedBall (0 : F) 1 := by
          simp only [Metric.mem_closedBall, dist_zero_right, u1, norm_smul, norm_inv,
            Real.norm_of_nonneg h1pos.le]
          calc ‖g1‖⁻¹ * ‖T (quotientMap g1)‖
              ≤ ‖g1‖⁻¹ * (‖T‖ * ‖quotientMap g1‖) :=
                mul_le_mul_of_nonneg_left (T.le_opNorm _) (inv_nonneg.mpr h1pos.le)
            _ ≤ ‖g1‖⁻¹ * (1 * ‖g1‖) := by
                rw [hT]
                gcongr
                exact Submodule.Quotient.norm_mk_le H1Zero g1
            _ = 1 := by rw [one_mul, inv_mul_cancel₀ h1]
        have hu2_ball : u2 ∈ Metric.closedBall (0 : F) 1 := by
          simp only [Metric.mem_closedBall, dist_zero_right, u2, norm_smul, norm_inv,
            Real.norm_of_nonneg h2pos.le]
          calc ‖g2‖⁻¹ * ‖T (quotientMap g2)‖
              ≤ ‖g2‖⁻¹ * (‖T‖ * ‖quotientMap g2‖) :=
                mul_le_mul_of_nonneg_left (T.le_opNorm _) (inv_nonneg.mpr h2pos.le)
            _ ≤ ‖g2‖⁻¹ * (1 * ‖g2‖) := by
                rw [hT]
                gcongr
                exact Submodule.Quotient.norm_mk_le H1Zero g2
            _ = 1 := by rw [one_mul, inv_mul_cancel₀ h2]
        have hcomb : y ∈ openSegment ℝ u1 u2 := by
          refine ⟨‖g1‖, ‖g2‖, h1pos, h2pos, hnorm_sum, ?_⟩
          simp only [u1, u2, smul_smul, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, one_smul]
          rw [← map_add, ← map_add, hsum_g, hqg]
        have hu1_eq : u1 = y := hext.2 hu1_ball hu2_ball hcomb
        have hTg1 : T (quotientMap g1) = ((‖g1‖ : ℂ) • y) := by
          have hreal : T (quotientMap g1) = ‖g1‖ • y := by
            calc T (quotientMap g1) = ‖g1‖ • u1 := by
                  simp [u1, smul_smul, mul_inv_cancel₀ h1]
              _ = ‖g1‖ • y := by rw [hu1_eq]
          simpa [Complex.real_smul] using hreal
        rw [show (hgm_mem1.indicator hA.nullMeasurableSet).toLp (A.indicator gm) = g1 from rfl, hTg1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
  let spanY : Submodule ℂ F := Submodule.span ℂ ({y} : Set F)
  have hspanY_closed : IsClosed (spanY : Set F) := by
    have : FiniteDimensional ℂ spanY :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton y)
    exact spanY.closed_of_finiteDimensional
  have hsimple_bdd : ∀ s : SimpleFunc CircleT ℂ, ∃ M : ℝ, ∀ t, ‖s t‖ ≤ M := by
    intro s
    have hfin : (Set.range fun t => ‖s t‖).Finite :=
      ((s.finite_range).image norm).subset (by rintro _ ⟨t, rfl⟩; exact ⟨s t, ⟨t, rfl⟩, rfl⟩)
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact ⟨M, fun t => hM ⟨t, rfl⟩⟩
  have hT_simple : ∀ (s : SimpleFunc CircleT ℂ),
      (h : MemLp (fun t => s t * gm t) 1 circleMeasure) →
      T (quotientMap (h.toLp (fun t => s t * gm t))) ∈ spanY := by
    intro s
    refine SimpleFunc.induction ?_ ?_ s
    · intro c A hA hmem
      have hEq : hmem.toLp (fun t => SimpleFunc.piecewise A hA (SimpleFunc.const CircleT c)
          (SimpleFunc.const CircleT 0) t * gm t) =
          c • (hgm_mem1.indicator hA.nullMeasurableSet).toLp (A.indicator gm) := by
        apply Lp.ext
        filter_upwards [hmem.coeFn_toLp,
          Lp.coeFn_smul c ((hgm_mem1.indicator hA.nullMeasurableSet).toLp (A.indicator gm)),
          (hgm_mem1.indicator hA.nullMeasurableSet).coeFn_toLp] with t ht1 ht2 ht3
        rw [ht1, ht2, Pi.smul_apply, ht3]
        by_cases htA : t ∈ A
        · simp [SimpleFunc.piecewise_apply, smul_eq_mul, htA]
        · simp [SimpleFunc.piecewise_apply, htA]
      rw [hEq, map_smul, map_smul]
      exact spanY.smul_mem c (hT_ind A hA)
    · intro s₁ s₂ _ ih1 ih2 hmem
      obtain ⟨M₁, hM₁⟩ := hsimple_bdd s₁
      obtain ⟨M₂, hM₂⟩ := hsimple_bdd s₂
      have hmem1 : MemLp (fun t => s₁ t * gm t) 1 circleMeasure :=
        memLp_one_iff_integrable.mpr ((hgm_mem1.integrable le_rfl).bdd_mul
          s₁.measurable.aestronglyMeasurable (Eventually.of_forall hM₁))
      have hmem2 : MemLp (fun t => s₂ t * gm t) 1 circleMeasure :=
        memLp_one_iff_integrable.mpr ((hgm_mem1.integrable le_rfl).bdd_mul
          s₂.measurable.aestronglyMeasurable (Eventually.of_forall hM₂))
      have hEq : hmem.toLp (fun t => (s₁ + s₂) t * gm t) =
          hmem1.toLp (fun t => s₁ t * gm t) + hmem2.toLp (fun t => s₂ t * gm t) := by
        apply Lp.ext
        filter_upwards [hmem.coeFn_toLp, Lp.coeFn_add (hmem1.toLp _) (hmem2.toLp _),
          hmem1.coeFn_toLp, hmem2.coeFn_toLp] with t ht1 ht2 ht3 ht4
        rw [ht1, ht2, Pi.add_apply, ht3, ht4, SimpleFunc.add_apply, add_mul]
      rw [hEq, map_add, map_add]
      exact spanY.add_mem (ih1 hmem1) (ih2 hmem2)
  have hT_bdd_mul : ∀ (ψ : CircleT → ℂ), Measurable ψ → (∃ M : ℝ, ∀ t, ‖ψ t‖ ≤ M) →
      (h : MemLp (fun t => ψ t * gm t) 1 circleMeasure) →
      T (quotientMap (h.toLp (fun t => ψ t * gm t))) ∈ spanY := by
    intro ψ hψ_meas ⟨M, hM⟩ hmem
    let seq : ℕ → SimpleFunc CircleT ℂ :=
      SimpleFunc.approxOn ψ hψ_meas Set.univ 0 (Set.mem_univ 0)
    have hseq_tend : ∀ t : CircleT, Tendsto (fun k => seq k t) atTop (𝓝 (ψ t)) :=
      fun t => SimpleFunc.tendsto_approxOn hψ_meas (Set.mem_univ 0) (by simp)
    have hseq_bound : ∀ k : ℕ, ∀ t : CircleT, ‖seq k t‖ ≤ 2 * M := by
      intro k t
      have h1 := SimpleFunc.norm_approxOn_zero_le hψ_meas (Set.mem_univ 0) t k
      linarith [hM t]
    have hseq_mem : ∀ k : ℕ, MemLp (fun t => seq k t * gm t) 1 circleMeasure := fun k =>
      memLp_one_iff_integrable.mpr
        ((hgm_mem1.integrable le_rfl).bdd_mul (seq k).measurable.aestronglyMeasurable
          (Eventually.of_forall (hseq_bound k)))
    have htend_L1 : Tendsto (fun k => (hseq_mem k).toLp (fun t => seq k t * gm t))
        atTop (𝓝 (hmem.toLp (fun t => ψ t * gm t))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : ∀ k : ℕ,
          ‖(hseq_mem k).toLp (fun t => seq k t * gm t) - hmem.toLp (fun t => ψ t * gm t)‖ =
            ∫ t : CircleT, ‖(seq k t - ψ t) * gm t‖ ∂circleMeasure := by
        intro k
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hseq_mem k).toLp _) (hmem.toLp _),
          (hseq_mem k).coeFn_toLp, hmem.coeFn_toLp] with t ht1 ht2 ht3
        rw [ht1, Pi.sub_apply, ht2, ht3, ← sub_mul]
      simp_rw [hnorm_eq]
      have hdom : Integrable (fun t : CircleT => (3 * M) * ‖gm t‖) circleMeasure :=
        (hgm_mem1.integrable le_rfl).norm.const_mul (3 * M)
      have hlim := tendsto_integral_of_dominated_convergence (F := fun k t => ‖(seq k t - ψ t) * gm t‖)
        (f := fun _ => (0 : ℝ))
        (fun t => (3 * M) * ‖gm t‖)
        (fun k => (((seq k).measurable.sub hψ_meas).mul hgm_meas.measurable).norm.aestronglyMeasurable)
        hdom
        (fun k => Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖seq k t - ψ t‖ ≤ ‖seq k t‖ + ‖ψ t‖ := norm_sub_le _ _
            _ ≤ 2 * M + M := add_le_add (hseq_bound k t) (hM t)
            _ = 3 * M := by ring)
        (Eventually.of_forall fun t => by
          simpa using (((hseq_tend t).sub_const (ψ t)).mul_const (gm t)).norm)
      simpa using hlim
    exact hspanY_closed.mem_of_tendsto
      ((T.comp quotientMap).continuous.continuousAt.tendsto.comp htend_L1)
      (Eventually.of_forall fun k => hT_simple (seq k) (hseq_mem k))
  let E : Set CircleT := {t : CircleT | gm t ≠ 0}
  have hE : MeasurableSet E := (measurableSet_singleton (0 : ℂ)).preimage hgm_meas.measurable |>.compl
  have hE_pos : 0 < circleMeasure E := by
    by_contra h0
    push Not at h0
    have hE0 : circleMeasure E = 0 := nonpos_iff_eq_zero.mp h0
    have hgm0 : gm =ᵐ[circleMeasure] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simpa [E] using hE0
    have hg0 : g = 0 := by
      apply Lp.ext
      filter_upwards [hgm_ae, hgm0, Lp.coeFn_zero ℂ 1 circleMeasure] with t ht1 ht2 ht3
      rw [ht1, ht2, ht3]
    rw [hg0, norm_zero] at hg_norm
    exact zero_ne_one hg_norm
  have hT_L1E : ∀ f ∈ L1Supported E, T (quotientMap f) ∈ spanY := by
    intro f hf
    let fm : CircleT → ℂ := (Lp.aestronglyMeasurable f).mk (f : CircleT → ℂ)
    have hfm_meas : StronglyMeasurable fm := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hfm_ae : (f : CircleT → ℂ) =ᵐ[circleMeasure] fm := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hfm_mem1 : MemLp fm 1 circleMeasure := (Lp.memLp f).ae_eq hfm_ae
    have hfm_supp : ∀ᵐ t : CircleT ∂circleMeasure, t ∉ E → fm t = 0 := by
      have hf' : ∀ᵐ t : CircleT ∂circleMeasure, t ∉ E → (f : CircleT → ℂ) t = 0 := hf
      filter_upwards [hf', hfm_ae] with t hft hEq htE
      rw [← hEq]; exact hft htE
    let A_k : ℕ → Set CircleT := fun k => {t : CircleT | ‖fm t‖ ≤ (k : ℝ) * ‖gm t‖ ∧ gm t ≠ 0}
    have hAk_meas : ∀ k : ℕ, MeasurableSet (A_k k) := fun k =>
      (measurableSet_le hfm_meas.norm.measurable (measurable_const.mul hgm_meas.norm.measurable)).inter hE
    let ψ_k : ℕ → CircleT → ℂ := fun k => (A_k k).indicator (fun t => fm t / gm t)
    have hψk_meas : ∀ k : ℕ, Measurable (ψ_k k) := fun k =>
      (hfm_meas.measurable.div hgm_meas.measurable).indicator (hAk_meas k)
    have hψk_bdd : ∀ k : ℕ, ∃ M : ℝ, ∀ t, ‖ψ_k k t‖ ≤ M := fun k =>
      ⟨(k : ℝ), fun t => by
        by_cases ht : t ∈ A_k k
        · simp only [ψ_k, Set.indicator_of_mem ht, norm_div]
          have hpos : 0 < ‖gm t‖ := norm_pos_iff.mpr ht.2
          exact (div_le_iff₀ hpos).mpr ht.1
        · simp [ψ_k, Set.indicator_of_notMem ht, Nat.cast_nonneg]⟩
    have hψk_mem : ∀ k : ℕ, MemLp (fun t => ψ_k k t * gm t) 1 circleMeasure := fun k =>
      memLp_one_iff_integrable.mpr
        ((hgm_mem1.integrable le_rfl).bdd_mul (hψk_meas k).aestronglyMeasurable
          (Eventually.of_forall (hψk_bdd k).choose_spec))
    have htend_f : Tendsto (fun k => (hψk_mem k).toLp (fun t => ψ_k k t * gm t)) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : ∀ k : ℕ,
          ‖(hψk_mem k).toLp (fun t => ψ_k k t * gm t) - f‖ =
            ∫ t : CircleT, ‖ψ_k k t * gm t - fm t‖ ∂circleMeasure := by
        intro k
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hψk_mem k).toLp _) f,
          (hψk_mem k).coeFn_toLp, hfm_ae] with t ht1 ht2 ht3
        rw [ht1, Pi.sub_apply, ht2, ht3]
      simp_rw [hnorm_eq]
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun k t => ‖ψ_k k t * gm t - fm t‖) (f := fun _ => (0 : ℝ))
        (fun t => ‖fm t‖)
        (fun k => (((hψk_meas k).mul hgm_meas.measurable).sub hfm_meas.measurable).norm.aestronglyMeasurable)
        (hfm_mem1.integrable le_rfl).norm
        (fun k => Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          by_cases ht : t ∈ A_k k
          · simp [ψ_k, Set.indicator_of_mem ht, div_mul_cancel₀ _ ht.2]
          · simp [ψ_k, Set.indicator_of_notMem ht])
        (by
          filter_upwards [hfm_supp] with t htsupp
          by_cases htE : t ∈ E
          · have hpos : 0 < ‖gm t‖ := norm_pos_iff.mpr htE
            obtain ⟨K, hK⟩ := exists_nat_gt (‖fm t‖ / ‖gm t‖)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop K] with k hk
            have htAk : t ∈ A_k k := by
              refine ⟨?_, htE⟩
              have hlt : ‖fm t‖ / ‖gm t‖ ≤ (k : ℝ) := le_trans hK.le (by exact_mod_cast hk)
              exact (div_le_iff₀ hpos).mp hlt
            simp [ψ_k, Set.indicator_of_mem htAk, div_mul_cancel₀ _ htE]
          · have hfm0 : fm t = 0 := htsupp htE
            have h0 : ∀ k, ‖ψ_k k t * gm t - fm t‖ = 0 := fun k => by
              have htnot : t ∉ A_k k := fun h => htE h.2
              simp [ψ_k, Set.indicator_of_notMem htnot, hfm0]
            simp_rw [h0]
            exact tendsto_const_nhds)
      simpa using hlim
    exact hspanY_closed.mem_of_tendsto
      ((T.comp quotientMap).continuous.continuousAt.tendsto.comp htend_f)
      (Eventually.of_forall fun k => hT_bdd_mul (ψ_k k) (hψk_meas k) (hψk_bdd k) (hψk_mem k))
  have hrange_le : LinearMap.range T.toLinearMap ≤ spanY := by
    have hM_le : Submodule.map quotientMap.toLinearMap (L1Supported E) ≤
        Submodule.comap T.toLinearMap spanY := by
      rintro _ ⟨f, hf, rfl⟩
      exact hT_L1E f hf
    have hcl : (Submodule.map quotientMap.toLinearMap (L1Supported E)).topologicalClosure ≤
        Submodule.comap T.toLinearMap spanY :=
      Submodule.topologicalClosure_minimal _ hM_le (hspanY_closed.preimage T.continuous)
    rw [dense_quotientMap_L1Supported hE hE_pos] at hcl
    rintro _ ⟨z, rfl⟩
    exact hcl trivial
  have hrange_eq : LinearMap.range T.toLinearMap = spanY := by
    apply le_antisymm hrange_le
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨x, rfl⟩
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [show T x = y from rfl, h0, norm_zero] at hTx
    exact zero_ne_one hTx
  rw [hrange_eq]
  exact rank_span_singleton_complex hy_ne

end ComplexHardyQuotient
