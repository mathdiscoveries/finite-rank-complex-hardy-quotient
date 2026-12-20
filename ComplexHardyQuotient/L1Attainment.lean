/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ComplexHardyQuotient.Fejer
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

/-!
# Proximinality of `H¹₀` in `L¹(𝕋)` (Minimal `L¹` Representatives)

Self-contained pure-kernel proof that every `x ∈ X = L¹(𝕋)/H¹₀` admits a minimal `L¹`
representative `g ∈ L¹(𝕋)` with `Q g = x` and `‖g‖₁ = ‖x‖`:
1. The closed subalgebra `AnalyticC` of continuous functions on `𝕋` with vanishing negative
   Fourier coefficients (closed under products, `tsum`s, `Complex.exp`, Blaschke factors, and
   analytic square roots of `1 - w z` for `‖w‖ < 1`).
2. Blaschke + square-root factorization `p(z) = U(z) V(z)` for any analytic polynomial `p` with
   `p(0) = 0` and no zeros on `|z| = 1`, satisfying `|U| = |V| = √|p|` on `𝕋`, `Û(n) = 0`
   (`n ≤ 0`), and `V̂(n) = 0` (`n < 0`).
3. Diagonal compactness extraction in `(ℕ → closedBall 0 √C)²`, reconstruction of `U, V ∈ L²(𝕋)`
   via `fourierBasis`, and `L¹` convergence via Fejér means (`fejerMeanLp`).
-/

@[expose] public section

namespace ComplexHardyQuotient

open MeasureTheory AddCircle Filter Topology Polynomial

/-! ### The closed subalgebra `AnalyticC` of `C(𝕋, ℂ)` -/

/-- Continuous functions on `𝕋` whose negative Fourier coefficients vanish. -/
def AnalyticC : Set C(CircleT, ℂ) :=
  {f | ∀ n : ℤ, n < 0 → fourierCoeff (T := (1 : ℝ)) f n = 0}

lemma zero_mem_analyticC : (0 : C(CircleT, ℂ)) ∈ AnalyticC := by
  intro n _
  simp [fourierCoeff]

lemma const_mem_analyticC (c : ℂ) : ContinuousMap.const CircleT c ∈ AnalyticC := by
  intro n hn
  have h1 : (ContinuousMap.const CircleT c : CircleT → ℂ) = fun t => c * fourier (T := (1 : ℝ)) 0 t := by
    ext t; simp
  rw [h1]
  have h2 : fourierCoeff (T := (1 : ℝ)) (fun t => c * fourier (T := (1 : ℝ)) 0 t) n =
      c * fourierCoeff (T := (1 : ℝ)) (fourier (T := (1 : ℝ)) 0) n := by
    simp only [fourierCoeff, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; ext t; ring
  rw [h2, fourierCoeff_fourier_one]
  have h0n : (0 : ℤ) ≠ n := by omega
  simp [h0n]

lemma one_mem_analyticC : (1 : C(CircleT, ℂ)) ∈ AnalyticC :=
  const_mem_analyticC 1

lemma add_mem_analyticC {f g : C(CircleT, ℂ)} (hf : f ∈ AnalyticC) (hg : g ∈ AnalyticC) :
    f + g ∈ AnalyticC := by
  intro n hn
  simp only [fourierCoeff, ContinuousMap.add_apply, smul_add]
  have hf_int : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-n) t • f t) circleMeasure :=
    (Continuous.smul (fourier (T := (1 : ℝ)) (-n)).continuous f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg_int : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-n) t • g t) circleMeasure :=
    (Continuous.smul (fourier (T := (1 : ℝ)) (-n)).continuous g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hf_int hg_int]
  exact (congrArg₂ (· + ·) (hf n hn) (hg n hn)).trans (add_zero 0)

lemma smul_mem_analyticC (c : ℂ) {f : C(CircleT, ℂ)} (hf : f ∈ AnalyticC) :
    c • f ∈ AnalyticC := by
  intro n hn
  simp only [fourierCoeff, ContinuousMap.smul_apply, smul_eq_mul]
  have h : (fun t => fourier (T := (1 : ℝ)) (-n) t * (c * f t)) =
      fun t => c * (fourier (T := (1 : ℝ)) (-n) t * f t) := by
    ext t; ring
  rw [h, integral_const_mul, show ∫ t, fourier (T := (1 : ℝ)) (-n) t * f t ∂circleMeasure =
    fourierCoeff (T := (1 : ℝ)) f n from rfl, hf n hn, mul_zero]

lemma sub_mem_analyticC {f g : C(CircleT, ℂ)} (hf : f ∈ AnalyticC) (hg : g ∈ AnalyticC) :
    f - g ∈ AnalyticC := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact add_mem_analyticC hf (smul_mem_analyticC (-1) hg)

lemma sum_mem_analyticC {ι : Type*} (s : Finset ι) (F : ι → C(CircleT, ℂ))
    (hF : ∀ i ∈ s, F i ∈ AnalyticC) : (∑ i ∈ s, F i) ∈ AnalyticC := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero_mem_analyticC
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_mem_analyticC (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma fourier_mem_analyticC {m : ℤ} (hm : 0 ≤ m) :
    fourier (T := (1 : ℝ)) m ∈ AnalyticC := by
  intro n hn
  rw [fourierCoeff_fourier_one]
  have hmn : m ≠ n := by omega
  simp [hmn]

lemma norm_fourierCoeff_sub_le_C (f g : C(CircleT, ℂ)) (n : ℤ) :
    ‖fourierCoeff (T := (1 : ℝ)) f n - fourierCoeff (T := (1 : ℝ)) g n‖ ≤ ‖f - g‖ := by
  have hsub : fourierCoeff (T := (1 : ℝ)) f n - fourierCoeff (T := (1 : ℝ)) g n =
      ∫ t : CircleT, fourier (T := (1 : ℝ)) (-n) t * (f t - g t) ∂circleMeasure := by
    simp only [fourierCoeff, smul_eq_mul]
    have hf_int : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-n) t * f t) circleMeasure :=
      (Continuous.mul (fourier (T := (1 : ℝ)) (-n)).continuous f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-n) t * g t) circleMeasure :=
      (Continuous.mul (fourier (T := (1 : ℝ)) (-n)).continuous g.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hf_int hg_int]
    congr 1; ext t; ring
  rw [hsub]
  calc ‖∫ t : CircleT, fourier (T := (1 : ℝ)) (-n) t * (f t - g t) ∂circleMeasure‖
      ≤ ∫ t : CircleT, ‖fourier (T := (1 : ℝ)) (-n) t * (f t - g t)‖ ∂circleMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _t : CircleT, ‖f - g‖ ∂circleMeasure := by
        refine integral_mono
          ((((fourier (T := (1 : ℝ)) (-n)).continuous.mul (f - g).continuous).norm).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun t => ?_
        rw [norm_mul, norm_fourier_one, one_mul]
        exact ContinuousMap.norm_coe_le_norm (f - g) t
    _ = ‖f - g‖ := by simp

lemma isClosed_analyticC : IsClosed AnalyticC := by
  have hEq : AnalyticC = ⋂ (n : ℤ) (_ : n < 0), (fun f : C(CircleT, ℂ) => fourierCoeff (T := (1 : ℝ)) f n) ⁻¹' {0} := by
    ext f; simp [AnalyticC]
  rw [hEq]
  refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_singleton.preimage ?_
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hg => ?_⟩
  rw [dist_eq_norm] at hg ⊢
  exact (norm_fourierCoeff_sub_le_C g f n).trans_lt hg

lemma tsum_mem_analyticC {F : ℕ → C(CircleT, ℂ)} (hF : ∀ k, F k ∈ AnalyticC)
    (hsum : Summable fun k => ‖F k‖) : (∑' k, F k) ∈ AnalyticC := by
  have hs : HasSum F (∑' k, F k) := (Summable.of_norm hsum).hasSum
  exact isClosed_analyticC.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun N => sum_mem_analyticC _ _ fun k _ => hF k)

lemma norm_fejerMean_le_sup {N : ℕ} (hN : 0 < N) (f : C(CircleT, ℂ)) (t : CircleT) :
    ‖fejerMean N (ContinuousMap.toLp 1 circleMeasure ℂ f) t‖ ≤ ‖f‖ := by
  rw [fejerMean_eq_integral]
  have hae : (fun s : CircleT => fejerKernel N (t - s) *
      (ContinuousMap.toLp 1 circleMeasure ℂ f : CircleT → ℂ) s) =ᵐ[circleMeasure]
      fun s => fejerKernel N (t - s) * f s := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure f] with s hs
    rw [hs]
  rw [integral_congr_ae hae]
  have hfejer_neg : ∀ u : CircleT, fejerKernel N (-u) = fejerKernel N u := by
    intro u
    have h1 : fejerKernel N (-u) = star (fejerKernel N u) := by
      simp only [fejerKernel_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun k _ => ?_
      have hre : star (fejerWeight N k) = fejerWeight N k := by
        unfold fejerWeight; split_ifs <;> simp
      rw [hre, ← fourier_one_neg]
      have hfou : fourier (T := (1 : ℝ)) k (-u) = fourier (T := (1 : ℝ)) (-k) u := by
        rw [fourier_apply, fourier_apply, smul_neg, neg_smul]
      rw [hfou, mul_comm]
    rw [h1]
    exact Complex.ext (by simp) (by simp [(fejerKernel_nonneg hN u).2])
  calc ‖∫ s : CircleT, fejerKernel N (t - s) * f s ∂circleMeasure‖
      ≤ ∫ s : CircleT, ‖fejerKernel N (t - s) * f s‖ ∂circleMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s : CircleT, ‖fejerKernel N (t - s)‖ * ‖f‖ ∂circleMeasure := by
        refine integral_mono
          ((((fejerKernel N).continuous.comp (continuous_const.sub continuous_id)).mul f.continuous).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((((fejerKernel N).continuous.comp (continuous_const.sub continuous_id)).norm.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun s => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f s) (norm_nonneg _)
    _ = (∫ s : CircleT, ‖fejerKernel N (s - t)‖ ∂circleMeasure) * ‖f‖ := by
        rw [integral_mul_const]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [show t - s = -(s - t) from (neg_sub s t).symm, hfejer_neg]
    _ = ‖f‖ := by
        rw [integral_sub_right_eq_self (fun s => ‖fejerKernel N s‖) t,
          integral_norm_fejerKernel hN, one_mul]

lemma mul_mem_analyticC {f g : C(CircleT, ℂ)} (hf : f ∈ AnalyticC) (hg : g ∈ AnalyticC) :
    f * g ∈ AnalyticC := by
  let f₁ : L1Circle := ContinuousMap.toLp 1 circleMeasure ℂ f
  let g₁ : L1Circle := ContinuousMap.toLp 1 circleMeasure ℂ g
  have hprod_mem : ∀ N : ℕ, fejerMean N f₁ * fejerMean N g₁ ∈ AnalyticC := by
    intro N
    have hmean_mem : ∀ h : C(CircleT, ℂ), h ∈ AnalyticC →
        fejerMean N (ContinuousMap.toLp 1 circleMeasure ℂ h) =
          ∑ k ∈ Finset.filter (fun k : ℤ => 0 ≤ k) (Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            (fejerWeight N k * fourierCoeff (T := (1 : ℝ)) h k) • fourier (T := (1 : ℝ)) k := by
      intro h hh
      ext t
      simp only [fejerMean_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : ℤ => 0 ≤ k) _)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [congrFun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure h)) k]
      · intro k hk hkn
        simp only [Finset.mem_filter, not_and, not_le] at hkn
        rw [congrFun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure h)) k,
          hh k (hkn hk), mul_zero, zero_mul]
    rw [hmean_mem f hf, hmean_mem g hg, Finset.sum_mul]
    refine sum_mem_analyticC _ _ fun k hk => ?_
    rw [Finset.mul_sum]
    refine sum_mem_analyticC _ _ fun l hl => ?_
    have hmul : ((fejerWeight N k * fourierCoeff (T := (1 : ℝ)) f k) • fourier (T := (1 : ℝ)) k) *
        ((fejerWeight N l * fourierCoeff (T := (1 : ℝ)) g l) • fourier (T := (1 : ℝ)) l) =
        ((fejerWeight N k * fourierCoeff (T := (1 : ℝ)) f k) *
          (fejerWeight N l * fourierCoeff (T := (1 : ℝ)) g l)) • fourier (T := (1 : ℝ)) (k + l) := by
      ext t
      simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [← fourier_one_mul k l t]
      ring
    rw [hmul]
    exact smul_mem_analyticC _ (fourier_mem_analyticC
      (add_nonneg (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2))
  intro n hn
  have hbound : ∀ N : ℕ, 0 < N →
      ‖fourierCoeff (T := (1 : ℝ)) (f * g) n‖ ≤
        ‖f‖ * ‖g₁ - fejerMeanLp N g₁‖ + ‖g‖ * ‖f₁ - fejerMeanLp N f₁‖ := by
    intro N hN
    have h0 : fourierCoeff (T := (1 : ℝ)) (fejerMean N f₁ * fejerMean N g₁) n = 0 :=
      hprod_mem N n hn
    rw [← sub_zero (fourierCoeff (T := (1 : ℝ)) (f * g) n), ← h0]
    have hsub : fourierCoeff (T := (1 : ℝ)) (f * g) n -
        fourierCoeff (T := (1 : ℝ)) (fejerMean N f₁ * fejerMean N g₁) n =
        ∫ t : CircleT, fourier (T := (1 : ℝ)) (-n) t *
          (f t * (g t - fejerMean N g₁ t) + (f t - fejerMean N f₁ t) * fejerMean N g₁ t) ∂circleMeasure := by
      simp only [fourierCoeff, smul_eq_mul, ContinuousMap.mul_apply]
      have h1_int : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-n) t * (f t * g t))
          circleMeasure :=
        (Continuous.mul (fourier (T := (1 : ℝ)) (-n)).continuous
          (Continuous.mul f.continuous g.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2_int : Integrable (fun t : CircleT => fourier (T := (1 : ℝ)) (-n) t *
          (fejerMean N f₁ t * fejerMean N g₁ t)) circleMeasure :=
        (Continuous.mul (fourier (T := (1 : ℝ)) (-n)).continuous
          (Continuous.mul (fejerMean N f₁).continuous (fejerMean N g₁).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub h1_int h2_int]
      congr 1; ext t; ring
    rw [hsub]
    have hg_L1 : ∫ t : CircleT, ‖g t - fejerMean N g₁ t‖ ∂circleMeasure = ‖g₁ - fejerMeanLp N g₁‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g₁ (fejerMeanLp N g₁),
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure g,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerMean N g₁)] with t ht1 ht2 ht3
      rw [ht1, Pi.sub_apply]
      dsimp only [g₁, fejerMeanLp]
      rw [ht2, ht3]
    have hf_L1 : ∫ t : CircleT, ‖f t - fejerMean N f₁ t‖ ∂circleMeasure = ‖f₁ - fejerMeanLp N f₁‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f₁ (fejerMeanLp N f₁),
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure f,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerMean N f₁)] with t ht1 ht2 ht3
      rw [ht1, Pi.sub_apply]
      dsimp only [f₁, fejerMeanLp]
      rw [ht2, ht3]
    calc ‖∫ t : CircleT, fourier (T := (1 : ℝ)) (-n) t *
            (f t * (g t - fejerMean N g₁ t) + (f t - fejerMean N f₁ t) * fejerMean N g₁ t) ∂circleMeasure‖
        ≤ ∫ t : CircleT, ‖fourier (T := (1 : ℝ)) (-n) t *
            (f t * (g t - fejerMean N g₁ t) + (f t - fejerMean N f₁ t) * fejerMean N g₁ t)‖ ∂circleMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : CircleT, (‖f‖ * ‖g t - fejerMean N g₁ t‖ + ‖g‖ * ‖f t - fejerMean N f₁ t‖) ∂circleMeasure := by
          refine integral_mono
            ((((fourier (T := (1 : ℝ)) (-n)).continuous.mul
              ((f.continuous.mul (g.continuous.sub (fejerMean N g₁).continuous)).add
                ((f.continuous.sub (fejerMean N f₁).continuous).mul (fejerMean N g₁).continuous))).norm).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((((g.continuous.sub (fejerMean N g₁).continuous).norm.const_mul ‖f‖).add
              ((f.continuous.sub (fejerMean N f₁).continuous).norm.const_mul ‖g‖)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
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
          have hi1 : Integrable (fun t : CircleT => ‖f‖ * ‖g t - fejerMean N g₁ t‖) circleMeasure :=
            (Continuous.mul continuous_const
              (Continuous.norm (Continuous.sub g.continuous (fejerMean N g₁).continuous))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun t : CircleT => ‖g‖ * ‖f t - fejerMean N f₁ t‖) circleMeasure :=
            (Continuous.mul continuous_const
              (Continuous.norm (Continuous.sub f.continuous (fejerMean N f₁).continuous))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hg_L1, hf_L1]
  have htend : Tendsto (fun N : ℕ => ‖f‖ * ‖g₁ - fejerMeanLp N g₁‖ + ‖g‖ * ‖f₁ - fejerMeanLp N f₁‖)
      atTop (𝓝 0) := by
    have hg0 : Tendsto (fun N => ‖g₁ - fejerMeanLp N g₁‖) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := g₁) |>.sub (tendsto_fejerMeanLp g₁)).norm
    have hf0 : Tendsto (fun N => ‖f₁ - fejerMeanLp N f₁‖) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := f₁) |>.sub (tendsto_fejerMeanLp f₁)).norm
    simpa using (hg0.const_mul ‖f‖).add (hf0.const_mul ‖g‖)
  have hle0 : ‖fourierCoeff (T := (1 : ℝ)) (f * g) n‖ ≤ 0 :=
    ge_of_tendsto htend (by
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact hbound N hN)
  exact norm_le_zero_iff.mp hle0

lemma pow_mem_analyticC {f : C(CircleT, ℂ)} (hf : f ∈ AnalyticC) (k : ℕ) :
    f ^ k ∈ AnalyticC := by
  induction k with
  | zero => simpa using one_mem_analyticC
  | succ k ih => rw [pow_succ]; exact mul_mem_analyticC ih hf

/-- Exponential of a function in `AnalyticC` stays in `AnalyticC`. -/
lemma exp_mem_analyticC {f : C(CircleT, ℂ)} (hf : f ∈ AnalyticC) :
    (⟨fun t => Complex.exp (f t), Complex.continuous_exp.comp f.continuous⟩ : C(CircleT, ℂ)) ∈
      AnalyticC := by
  let F : ℕ → C(CircleT, ℂ) := fun k => (((k.factorial : ℂ)⁻¹) • (f ^ k))
  have hsum_norm : Summable fun k => ‖F k‖ := by
    have hdom : Summable fun k : ℕ => ‖f‖ ^ k / (k.factorial : ℝ) :=
      Real.summable_pow_div_factorial ‖f‖
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    simp only [F, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases k with _ | k
    · simp only [pow_zero]
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro _; simp
    · exact norm_pow_le' f (Nat.succ_pos k)
  have htsum_mem : (∑' k, F k) ∈ AnalyticC :=
    tsum_mem_analyticC (fun k => smul_mem_analyticC _ (pow_mem_analyticC hf k)) hsum_norm
  have hEq : (⟨fun t => Complex.exp (f t), Complex.continuous_exp.comp f.continuous⟩ : C(CircleT, ℂ)) =
      ∑' k, F k := by
    ext t
    have hs1 : HasSum (fun k => F k t) ((∑' k, F k) t) :=
      (ContinuousMap.evalCLM ℂ t).hasSum (Summable.of_norm hsum_norm).hasSum
    have hs2 : HasSum (fun k => F k t) (Complex.exp (f t)) := by
      have h1 : Complex.exp (f t) = ∑' k : ℕ, (f t) ^ k / (k.factorial : ℂ) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      have hs : Summable fun k : ℕ => (f t) ^ k / (k.factorial : ℂ) := by
        refine (Real.summable_pow_div_factorial ‖f t‖).of_norm_bounded fun k => ?_
        simp [norm_pow]
      have h2 := hs.hasSum
      rw [← h1] at h2
      refine h2.congr_fun fun k => ?_
      simp [F, div_eq_inv_mul]
    exact hs2.unique hs1
  rwa [hEq]

/-! ### Blaschke factors and analytic square roots of `1 - w z` -/

/-- Blaschke factor `B_α(z) = (z - α) / (1 - ᾱ z)` for `‖α‖ < 1`. -/
noncomputable def blaschkeFactor (α : ℂ) (hα : ‖α‖ < 1) : C(CircleT, ℂ) :=
  ⟨fun t => (fourier (T := (1 : ℝ)) 1 t - α) / (1 - star α * fourier (T := (1 : ℝ)) 1 t),
    ((fourier (T := (1 : ℝ)) 1).continuous.sub continuous_const).div
      (continuous_const.sub (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous))
      fun t => by
        intro h0
        have h1 : star α * fourier (T := (1 : ℝ)) 1 t = 1 := (sub_eq_zero.mp h0).symm
        have h2 := congrArg norm h1
        rw [norm_mul, norm_star, norm_fourier_one, mul_one, norm_one] at h2
        linarith⟩

lemma norm_blaschkeFactor (α : ℂ) (hα : ‖α‖ < 1) (t : CircleT) :
    ‖blaschkeFactor α hα t‖ = 1 := by
  dsimp only [blaschkeFactor, ContinuousMap.coe_mk]
  set z := fourier (T := (1 : ℝ)) 1 t
  have hz : ‖z‖ = 1 := norm_fourier_one 1 t
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hden : ‖1 - star α * z‖ = ‖z - α‖ := by
    have h1 : 1 - star α * z = z * star (z - α) := by
      have hsub : star (z - α) = star z - star α := star_sub z α
      rw [hsub, mul_sub, hzz, mul_comm z (star α)]
    rw [h1, norm_mul, hz, one_mul, norm_star]
  have hne : ‖z - α‖ ≠ 0 := by
    intro h0
    have hza : z = α := sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [← hza, hz] at hα
    exact lt_irrefl 1 hα
  rw [norm_div, hden, div_self hne]

lemma blaschkeFactor_mul (α : ℂ) (hα : ‖α‖ < 1) (t : CircleT) :
    blaschkeFactor α hα t * (1 - star α * fourier (T := (1 : ℝ)) 1 t) =
      fourier (T := (1 : ℝ)) 1 t - α := by
  dsimp only [blaschkeFactor, ContinuousMap.coe_mk]
  have hne : 1 - star α * fourier (T := (1 : ℝ)) 1 t ≠ 0 := by
    intro h0
    have h1 : star α * fourier (T := (1 : ℝ)) 1 t = 1 := (sub_eq_zero.mp h0).symm
    have h2 := congrArg norm h1
    rw [norm_mul, norm_star, norm_fourier_one, mul_one, norm_one] at h2
    linarith
  exact div_mul_cancel₀ _ hne

lemma blaschkeFactor_mem_analyticC (α : ℂ) (hα : ‖α‖ < 1) :
    blaschkeFactor α hα ∈ AnalyticC := by
  let G : ℕ → C(CircleT, ℂ) := fun k => (star α ^ k) • fourier (T := (1 : ℝ)) (k : ℤ)
  have hsum_norm : Summable fun k => ‖G k‖ := by
    have hdom : Summable fun k : ℕ => ‖α‖ ^ k := summable_geometric_of_lt_one (norm_nonneg α) hα
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    simp only [G, norm_smul, norm_pow, norm_star, fourier_norm, mul_one, le_rfl]
  have hinv_mem : (∑' k, G k) ∈ AnalyticC :=
    tsum_mem_analyticC (fun k => smul_mem_analyticC _ (fourier_mem_analyticC (Int.natCast_nonneg k)))
      hsum_norm
  have hEq : blaschkeFactor α hα = (fourier (T := (1 : ℝ)) 1 - ContinuousMap.const CircleT α) *
      (∑' k, G k) := by
    ext t
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    have hs1 : HasSum (fun k => G k t) ((∑' k, G k) t) :=
      (ContinuousMap.evalCLM ℂ t).hasSum (Summable.of_norm hsum_norm).hasSum
    have hnorm_lt : ‖star α * fourier (T := (1 : ℝ)) 1 t‖ < 1 := by
      rw [norm_mul, norm_star, norm_fourier_one, mul_one]; exact hα
    have hs2 : HasSum (fun k => G k t) (1 - star α * fourier (T := (1 : ℝ)) 1 t)⁻¹ := by
      have hgeom := hasSum_geometric_of_norm_lt_one hnorm_lt
      refine hgeom.congr_fun fun k => ?_
      have hpow : (fourier (T := (1 : ℝ)) 1 t) ^ k = fourier (T := (1 : ℝ)) (k : ℤ) t := by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ, ih, fourier_one_mul]
            push_cast; rfl
      simp only [G, ContinuousMap.smul_apply, smul_eq_mul, mul_pow, hpow]
    rw [← hs2.unique hs1]
    rfl
  rw [hEq]
  exact mul_mem_analyticC (sub_mem_analyticC (fourier_mem_analyticC (by omega))
    (const_mem_analyticC α)) hinv_mem

/-- Analytic square root `S_w(z) = exp((1/2) log(1 - w z))` of `1 - w z` for `‖w‖ < 1`. -/
noncomputable def sqrtFactor (w : ℂ) (hw : ‖w‖ < 1) : C(CircleT, ℂ) :=
  ⟨fun t => Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - w * fourier (T := (1 : ℝ)) 1 t)),
    Complex.continuous_exp.comp (continuous_const.mul (Continuous.clog
      (continuous_const.sub (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous))
      fun t => by
        left
        have hre : (w * fourier (T := (1 : ℝ)) 1 t).re ≤ ‖w * fourier (T := (1 : ℝ)) 1 t‖ :=
          Complex.re_le_norm _
        rw [norm_mul, norm_fourier_one, mul_one] at hre
        simp only [Complex.sub_re, Complex.one_re]
        linarith))⟩

lemma sqrtFactor_sq (w : ℂ) (hw : ‖w‖ < 1) (t : CircleT) :
    sqrtFactor w hw t * sqrtFactor w hw t = 1 - w * fourier (T := (1 : ℝ)) 1 t := by
  dsimp only [sqrtFactor, ContinuousMap.coe_mk]
  rw [← Complex.exp_add]
  have hhalf : (1 / 2 : ℂ) * Complex.log (1 - w * fourier (T := (1 : ℝ)) 1 t) +
      (1 / 2 : ℂ) * Complex.log (1 - w * fourier (T := (1 : ℝ)) 1 t) =
      Complex.log (1 - w * fourier (T := (1 : ℝ)) 1 t) := by ring
  rw [hhalf, Complex.exp_log]
  intro h0
  have h1 : w * fourier (T := (1 : ℝ)) 1 t = 1 := (sub_eq_zero.mp h0).symm
  have h2 := congrArg norm h1
  rw [norm_mul, norm_fourier_one, mul_one, norm_one] at h2
  linarith

lemma sqrtFactor_mem_analyticC (w : ℂ) (hw : ‖w‖ < 1) :
    sqrtFactor w hw ∈ AnalyticC := by
  let L : ℕ → C(CircleT, ℂ) := fun n =>
    (- (w ^ (n + 1) / ((n + 1 : ℕ) : ℂ))) • fourier (T := (1 : ℝ)) ((n + 1 : ℕ) : ℤ)
  have hsum_norm : Summable fun n => ‖L n‖ := by
    have hdom : Summable fun n : ℕ => ‖w‖ ^ (n + 1) :=
      (summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective Nat.succ_injective
    refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    simp only [L, norm_smul, norm_neg, norm_div, norm_pow, Complex.norm_natCast, fourier_norm, mul_one]
    have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact div_le_self (pow_nonneg (norm_nonneg w) _) hge1
  have hlog_mem : (∑' n, L n) ∈ AnalyticC :=
    tsum_mem_analyticC (fun n => smul_mem_analyticC _ (fourier_mem_analyticC (Int.natCast_nonneg _)))
      hsum_norm
  have hlog_eq : ∀ t : CircleT, (∑' n, L n) t = Complex.log (1 - w * fourier (T := (1 : ℝ)) 1 t) := by
    intro t
    have hs1 : HasSum (fun n => L n t) ((∑' n, L n) t) :=
      (ContinuousMap.evalCLM ℂ t).hasSum (Summable.of_norm hsum_norm).hasSum
    have hnorm_lt : ‖w * fourier (T := (1 : ℝ)) 1 t‖ < 1 := by
      rw [norm_mul, norm_fourier_one, mul_one]; exact hw
    have hs2 : HasSum (fun n => L n t) (Complex.log (1 - w * fourier (T := (1 : ℝ)) 1 t)) := by
      have hneg := (Complex.hasSum_taylorSeries_neg_log' hnorm_lt).neg
      rw [neg_neg] at hneg
      refine hneg.congr_fun fun n => ?_
      have hpow : (fourier (T := (1 : ℝ)) 1 t) ^ (n + 1) =
          fourier (T := (1 : ℝ)) ((n + 1 : ℕ) : ℤ) t := by
        have h : ∀ m : ℕ, (fourier (T := (1 : ℝ)) 1 t) ^ m = fourier (T := (1 : ℝ)) (m : ℤ) t := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ, ih, fourier_one_mul]; push_cast; rfl
        exact h (n + 1)
      simp only [L, ContinuousMap.smul_apply, smul_eq_mul, mul_pow, hpow, neg_mul, div_mul_eq_mul_div]
      push_cast; rfl
    exact hs1.unique hs2
  have hexp := exp_mem_analyticC (smul_mem_analyticC (1 / 2 : ℂ) hlog_mem)
  have hEq : sqrtFactor w hw =
      ⟨fun t => Complex.exp (((1 / 2 : ℂ) • ∑' n, L n) t),
        Complex.continuous_exp.comp ((1 / 2 : ℂ) • ∑' n, L n).continuous⟩ := by
    ext t
    simp only [sqrtFactor, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, hlog_eq t]
  rwa [hEq]

/-! ### Factorization of analytic polynomials without unit-circle zeros -/

lemma factor_multiset_no_unit_roots (s : Multiset ℂ) (hs : ∀ r ∈ s, ‖r‖ ≠ 1) :
    ∃ B V : C(CircleT, ℂ), B ∈ AnalyticC ∧ V ∈ AnalyticC ∧ (∀ t, ‖B t‖ = 1) ∧
      ∀ t : CircleT, B t * (V t * V t) = (s.map fun r => fourier (T := (1 : ℝ)) 1 t - r).prod := by
  induction s using Multiset.induction with
  | empty =>
      exact ⟨1, 1, one_mem_analyticC, one_mem_analyticC, fun _ => norm_one, fun _ => by simp⟩
  | cons r s ih =>
      have hr : ‖r‖ ≠ 1 := hs r (Multiset.mem_cons_self r s)
      obtain ⟨B, V, hB, hV, hB1, hprod⟩ :=
        ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · refine ⟨blaschkeFactor r hlt * B, sqrtFactor (star r) (by rwa [norm_star]) * V,
          mul_mem_analyticC (blaschkeFactor_mem_analyticC r hlt) hB,
          mul_mem_analyticC (sqrtFactor_mem_analyticC (star r) (by rwa [norm_star])) hV,
          fun t => by simp [norm_blaschkeFactor r hlt t, hB1 t], fun t => ?_⟩
        simp only [ContinuousMap.mul_apply, Multiset.map_cons, Multiset.prod_cons]
        have h1 := blaschkeFactor_mul r hlt t
        have h2 := sqrtFactor_sq (star r) (by rwa [norm_star]) t
        have h3 := hprod t
        calc blaschkeFactor r hlt t * B t *
              (sqrtFactor (star r) (by rwa [norm_star]) t * V t *
                (sqrtFactor (star r) (by rwa [norm_star]) t * V t))
            = (blaschkeFactor r hlt t * (sqrtFactor (star r) (by rwa [norm_star]) t *
                sqrtFactor (star r) (by rwa [norm_star]) t)) * (B t * (V t * V t)) := by ring
          _ = (fourier (T := (1 : ℝ)) 1 t - r) *
                (s.map fun a => fourier (T := (1 : ℝ)) 1 t - a).prod := by rw [h2, h1, h3]
      · have hr0 : r ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        have hinv_lt : ‖r⁻¹‖ < 1 := by
          rw [norm_inv]
          exact (inv_lt_one_iff₀.mpr (Or.inr hgt))
        obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (-r) (by norm_num : 0 < 2)
        refine ⟨B, (c₀ • sqrtFactor r⁻¹ hinv_lt) * V, hB,
          mul_mem_analyticC (smul_mem_analyticC c₀ (sqrtFactor_mem_analyticC r⁻¹ hinv_lt)) hV,
          hB1, fun t => ?_⟩
        simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
          Multiset.map_cons, Multiset.prod_cons]
        have h2 := sqrtFactor_sq r⁻¹ hinv_lt t
        have h3 := hprod t
        have hc₀' : c₀ * c₀ = -r := by simpa [sq] using hc₀
        have halg : (-r) * (1 - r⁻¹ * fourier (T := (1 : ℝ)) 1 t) =
            fourier (T := (1 : ℝ)) 1 t - r := by
          have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
          linear_combination fourier (T := (1 : ℝ)) 1 t * this
        calc B t * (c₀ * sqrtFactor r⁻¹ hinv_lt t * V t * (c₀ * sqrtFactor r⁻¹ hinv_lt t * V t))
            = (c₀ * c₀) * (sqrtFactor r⁻¹ hinv_lt t * sqrtFactor r⁻¹ hinv_lt t) *
                (B t * (V t * V t)) := by ring
          _ = (fourier (T := (1 : ℝ)) 1 t - r) *
                (s.map fun a => fourier (T := (1 : ℝ)) 1 t - a).prod := by rw [hc₀', h2, halg, h3]

lemma factor_poly_no_unit_roots (p : Polynomial ℂ) (hp0 : p.eval 0 = 0)
    (hno : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) :
    ∃ U V : C(CircleT, ℂ),
      (∀ t, U t * V t = p.eval (fourier (T := (1 : ℝ)) 1 t)) ∧
      (∀ t, ‖U t‖ = ‖V t‖) ∧
      (∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) U n = 0) ∧
      (∀ n : ℤ, n < 0 → fourierCoeff (T := (1 : ℝ)) V n = 0) := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨0, 0, fun _ => by simp, fun _ => rfl, fun n _ => by simp [fourierCoeff],
      fun n _ => by simp [fourierCoeff]⟩
  · have hmem0 : (0 : ℂ) ∈ p.roots := (Polynomial.mem_roots hp).mpr hp0
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem0
    have hs_no : ∀ r ∈ s, ‖r‖ ≠ 1 := by
      intro r hr h1
      have hroot : p.eval r = 0 := (Polynomial.mem_roots hp).mp (by rw [hs]; exact Multiset.mem_cons_of_mem hr)
      exact hno r h1 hroot
    obtain ⟨B, V₀, hB, hV₀, hB1, hprod⟩ := factor_multiset_no_unit_roots s hs_no
    obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq p.leadingCoeff (by norm_num : 0 < 2)
    let V : C(CircleT, ℂ) := c₀ • V₀
    let U : C(CircleT, ℂ) := fourier (T := (1 : ℝ)) 1 * B * V
    have hV_mem : V ∈ AnalyticC := smul_mem_analyticC c₀ hV₀
    have hBV_mem : B * V ∈ AnalyticC := mul_mem_analyticC hB hV_mem
    refine ⟨U, V, fun t => ?_, fun t => ?_, fun n hn => ?_, fun n hn => hV_mem n hn⟩
    · have hsplit := (IsAlgClosed.splits p).eval_eq_prod_roots (fourier (T := (1 : ℝ)) 1 t)
      rw [hs, Multiset.map_cons, Multiset.prod_cons, sub_zero] at hsplit
      rw [hsplit]
      have hc₀' : c₀ * c₀ = p.leadingCoeff := by simpa [sq] using hc₀
      simp only [U, V, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have h3 := hprod t
      calc fourier (T := (1 : ℝ)) 1 t * B t * (c₀ * V₀ t) * (c₀ * V₀ t)
          = (c₀ * c₀) * (fourier (T := (1 : ℝ)) 1 t * (B t * (V₀ t * V₀ t))) := by ring
        _ = p.leadingCoeff * (fourier (T := (1 : ℝ)) 1 t *
              (s.map fun r => fourier (T := (1 : ℝ)) 1 t - r).prod) := by rw [hc₀', h3]
    · simp only [U, ContinuousMap.mul_apply, norm_mul, norm_fourier_one, hB1 t, one_mul]
    · have hshift : fourierCoeff (T := (1 : ℝ)) U n =
          fourierCoeff (T := (1 : ℝ)) (B * V) (n - 1) := by
        simp only [U, fourierCoeff, ContinuousMap.mul_apply, smul_eq_mul]
        congr 1; ext t
        have h1 : fourier (T := (1 : ℝ)) (-n) t * fourier (T := (1 : ℝ)) 1 t =
            fourier (T := (1 : ℝ)) (-(n - 1)) t := by
          rw [fourier_one_mul, show -n + 1 = -(n - 1) by ring]
        calc fourier (T := (1 : ℝ)) (-n) t * (fourier (T := (1 : ℝ)) 1 t * B t * V t)
            = (fourier (T := (1 : ℝ)) (-n) t * fourier (T := (1 : ℝ)) 1 t) * (B t * V t) := by ring
          _ = fourier (T := (1 : ℝ)) (-(n - 1)) t * (B t * V t) := by rw [h1]
      rw [hshift]
      exact hBV_mem (n - 1) (by omega)

/-- Approximate any `h ∈ H¹₀` in `L¹(𝕋)` by a polynomial `p(z)` with `p(0) = 0` and no zeros on `|z| = 1`. -/
lemma exists_poly_approx_H1Zero {h : L1Circle} (hh : h ∈ H1Zero) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, p.eval 0 = 0 ∧ (∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) ∧
      ‖h - ContinuousMap.toLp 1 circleMeasure ℂ
        ⟨fun t => p.eval (fourier (T := (1 : ℝ)) 1 t),
          p.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩‖ < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_fejerMeanLp h) (ε / 2) (half_pos hε)
  have hdistN : ‖h - fejerMeanLp N h‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hN N le_rfl
  -- Represent `fejerMean N h` as a polynomial `P(z)` with `P(0) = 0`.
  let P : Polynomial ℂ :=
    ∑ k ∈ Finset.Ico 1 N,
      Polynomial.C (fejerWeight N (k : ℤ) * fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) (k : ℤ)) *
        Polynomial.X ^ k
  have hP0 : P.eval 0 = 0 := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    simp [zero_pow hk0]
  have hP_eq : ∀ t : CircleT, P.eval (fourier (T := (1 : ℝ)) 1 t) = fejerMean N h t := by
    intro t
    have hpow : ∀ m : ℕ, (fourier (T := (1 : ℝ)) 1 t) ^ m = fourier (T := (1 : ℝ)) (m : ℤ) t := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, fourier_one_mul]; push_cast; rfl
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hpow, fejerMean_apply]
    let Spos : Finset ℤ := Finset.filter (fun k : ℤ => 0 < k) (Finset.Ioo (-(N : ℤ)) (N : ℤ))
    have hS : ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) k * fourier (T := (1 : ℝ)) k t =
        ∑ k ∈ Spos,
          fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) k * fourier (T := (1 : ℝ)) k t := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : ℤ => 0 < k) _)]
      intro k hk hkn
      simp only [Finset.mem_filter, not_and, not_lt] at hkn
      rw [hh k (hkn hk), mul_zero, zero_mul]
    rw [hS]
    refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_ ?_)
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Spos, Finset.mem_filter, Finset.mem_Ioo]
      omega
    · intro a _ b _ hab; exact Int.ofNat.inj hab
    · intro k hk
      simp only [Spos, Finset.mem_filter, Finset.mem_Ioo] at hk
      refine ⟨k.toNat, ?_, by omega⟩
      simp only [Finset.mem_Ico]; omega
    · intro k _; rfl
  -- Perturb `P(z)` radially by `r ∈ (0, 1)` close to `1` so `P_r(z) = P(r z)` has no roots on `|z| = 1`.
  have hcont_r : Continuous fun r : ℝ =>
      (⟨fun t => P.eval ((r : ℂ) * fourier (T := (1 : ℝ)) 1 t),
        P.continuous.comp (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous)⟩ : C(CircleT, ℂ)) := by
    rw [Metric.continuous_iff]
    intro r₀ δ hδ
    have huc : UniformContinuousOn (fun z : ℂ => P.eval z) (Metric.closedBall (0 : ℂ) (|r₀| + 1)) :=
      (isCompact_closedBall (0 : ℂ) (|r₀| + 1)).uniformContinuousOn_of_continuous P.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, hη_bound⟩ := huc (δ / 2) (half_pos hδ)
    refine ⟨min η 1, lt_min hη zero_lt_one, fun r hr => ?_⟩
    rw [Real.dist_eq] at hr
    have hr1 : |r - r₀| < 1 := lt_of_lt_of_le hr (min_le_right _ _)
    have hrη : |r - r₀| < η := lt_of_lt_of_le hr (min_le_left _ _)
    have hle : ‖(⟨fun t => P.eval ((r : ℂ) * fourier (T := (1 : ℝ)) 1 t),
        P.continuous.comp (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous)⟩ : C(CircleT, ℂ)) -
        ⟨fun t => P.eval ((r₀ : ℂ) * fourier (T := (1 : ℝ)) 1 t),
        P.continuous.comp (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous)⟩‖ ≤ δ / 2 := by
      rw [ContinuousMap.norm_le _ (half_pos hδ).le]
      intro t
      have hball1 : (r : ℂ) * fourier (T := (1 : ℝ)) 1 t ∈ Metric.closedBall (0 : ℂ) (|r₀| + 1) := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_fourier_one, mul_one]
        linarith [abs_sub_abs_le_abs_sub r r₀]
      have hball2 : (r₀ : ℂ) * fourier (T := (1 : ℝ)) 1 t ∈ Metric.closedBall (0 : ℂ) (|r₀| + 1) := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_fourier_one, mul_one]
        linarith
      have hdist_z : dist ((r : ℂ) * fourier (T := (1 : ℝ)) 1 t)
          ((r₀ : ℂ) * fourier (T := (1 : ℝ)) 1 t) < η := by
        rw [dist_eq_norm, ← sub_mul, norm_mul, norm_fourier_one, mul_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact hrη
      change ‖P.eval ((r : ℂ) * fourier (T := (1 : ℝ)) 1 t) -
        P.eval ((r₀ : ℂ) * fourier (T := (1 : ℝ)) 1 t)‖ ≤ δ / 2
      rw [← dist_eq_norm]
      exact (hη_bound _ hball1 _ hball2 hdist_z).le
    rw [dist_eq_norm]
    linarith
  have h1_ball : ∃ η > 0, ∀ r : ℝ, |r - 1| < η →
      ‖(⟨fun t => P.eval ((r : ℂ) * fourier (T := (1 : ℝ)) 1 t),
          P.continuous.comp (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous)⟩ : C(CircleT, ℂ)) -
        fejerMean N h‖ < ε / 2 := by
    have ht := Metric.continuous_iff.mp hcont_r 1 (ε / 2) (half_pos hε)
    obtain ⟨η, hη, hη'⟩ := ht
    refine ⟨η, hη, fun r hr => ?_⟩
    have h1 := hη' r (by rwa [Real.dist_eq])
    rw [dist_eq_norm] at h1
    have hfejer_eq : (⟨fun t => P.eval (((1 : ℝ) : ℂ) * fourier (T := (1 : ℝ)) 1 t),
        P.continuous.comp (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous)⟩ : C(CircleT, ℂ)) =
        fejerMean N h := by
      ext t
      simp only [ContinuousMap.coe_mk, Complex.ofReal_one, one_mul]
      exact hP_eq t
    rwa [hfejer_eq] at h1
  obtain ⟨η, hη, hη_bound⟩ := h1_ball
  -- Pick `r ∈ (max (1 - η) 0, 1)` outside the finite set `{‖a‖ | a ∈ P.roots}`.
  let a_lo : ℝ := max (1 - η) 0
  have ha_lt : a_lo < 1 := max_lt (by linarith) zero_lt_one
  have hinf : (Set.Ioo a_lo 1).Infinite := Set.Ioo_infinite ha_lt
  have hfin : (Set.image (fun a : ℂ => ‖a‖) {a | a ∈ P.roots}).Finite := by
    have hset : {a : ℂ | a ∈ P.roots} = (P.roots.toFinset : Set ℂ) := by
      ext a; simp
    rw [hset]
    exact (P.roots.toFinset.finite_toSet).image _
  obtain ⟨r, hr_mem, hr_not⟩ := (hinf.sdiff hfin).nonempty
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr_mem.1
  have hr_lt1 : r < 1 := hr_mem.2
  have hr_dist : |r - 1| < η := by
    rw [abs_lt]
    constructor
    · linarith [le_max_left (1 - η) 0, hr_mem.1]
    · linarith
  by_cases hP_zero : P = 0
  · let Pr : Polynomial ℂ := Polynomial.C ((ε / 4 : ℝ) : ℂ) * Polynomial.X
    have hPr0 : Pr.eval 0 = 0 := by simp [Pr]
    have hPr_no : ∀ z : ℂ, ‖z‖ = 1 → Pr.eval z ≠ 0 := by
      intro z hz
      simp only [Pr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      refine mul_ne_zero ?_ (by intro h0; rw [h0, norm_zero] at hz; norm_num at hz)
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hfejer0 : fejerMeanLp N h = 0 := by
      have hC0 : fejerMean N h = 0 := by
        ext t; rw [← hP_eq t, hP_zero]; simp
      simp [fejerMeanLp, hC0]
    have hPr_L1 : ‖ContinuousMap.toLp 1 circleMeasure ℂ
        ⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
          Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩‖ ≤ ε / 4 := by
      rw [L1.norm_eq_integral_norm]
      have hae : (fun t => ‖(ContinuousMap.toLp 1 circleMeasure ℂ
          (⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
            Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩ : C(CircleT, ℂ)) : CircleT → ℂ) t‖)
          =ᵐ[circleMeasure] fun _ => ε / 4 := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure
          (⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
            Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩ : C(CircleT, ℂ))] with t ht
        rw [ht]
        simp only [Pr, ContinuousMap.coe_mk, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, norm_mul, Complex.norm_real, norm_fourier_one, mul_one,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 4)]
      rw [integral_congr_ae hae]
      simp
    refine ⟨Pr, hPr0, hPr_no, ?_⟩
    rw [hfejer0, sub_zero] at hdistN
    calc ‖h - ContinuousMap.toLp 1 circleMeasure ℂ
            ⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
              Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩‖
        ≤ ‖h‖ + ‖ContinuousMap.toLp 1 circleMeasure ℂ
            ⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
              Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 4 := by linarith
      _ < ε := by linarith
  · let Pr : Polynomial ℂ := P.comp (Polynomial.C (r : ℂ) * Polynomial.X)
    have hPr0 : Pr.eval 0 = 0 := by
      simp [Pr, Polynomial.eval_comp, hP0]
    have hPr_no : ∀ z : ℂ, ‖z‖ = 1 → Pr.eval z ≠ 0 := by
      intro z hz hzero
      simp only [Pr, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hzero
      have hroot : (r : ℂ) * z ∈ P.roots := (Polynomial.mem_roots hP_zero).mpr hzero
      apply hr_not
      refine ⟨(r : ℂ) * z, hroot, ?_⟩
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hz, mul_one]
    have hPr_close :
        ‖ContinuousMap.toLp 1 circleMeasure ℂ
          ⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
            Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩ - fejerMeanLp N h‖ < ε / 2 := by
      let fPr : C(CircleT, ℂ) :=
        ⟨fun t => P.eval ((r : ℂ) * fourier (T := (1 : ℝ)) 1 t),
          P.continuous.comp (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous)⟩
      have hEqC : (⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
          Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩ : C(CircleT, ℂ)) = fPr := by
        ext t; simp [Pr, fPr, Polynomial.eval_comp]
      rw [hEqC, fejerMeanLp, ← map_sub]
      have hL1_le : ‖ContinuousMap.toLp 1 circleMeasure ℂ (fPr - fejerMean N h)‖ ≤
          ‖fPr - fejerMean N h‖ := by
        rw [L1.norm_eq_integral_norm]
        calc ∫ t : CircleT, ‖(ContinuousMap.toLp 1 circleMeasure ℂ (fPr - fejerMean N h) : CircleT → ℂ) t‖ ∂circleMeasure
            = ∫ t : CircleT, ‖(fPr - fejerMean N h) t‖ ∂circleMeasure :=
              integral_congr_ae (by
                filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fPr - fejerMean N h)] with t ht
                rw [ht])
          _ ≤ ∫ _t : CircleT, ‖fPr - fejerMean N h‖ ∂circleMeasure :=
              integral_mono ((fPr - fejerMean N h).continuous.norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) (integrable_const _)
                (fun t => ContinuousMap.norm_coe_le_norm _ t)
          _ = ‖fPr - fejerMean N h‖ := by simp
      exact hL1_le.trans_lt (hη_bound r hr_dist)
    refine ⟨Pr, hPr0, hPr_no, ?_⟩
    calc ‖h - ContinuousMap.toLp 1 circleMeasure ℂ
            ⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
              Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩‖
        ≤ ‖h - fejerMeanLp N h‖ +
            ‖fejerMeanLp N h - ContinuousMap.toLp 1 circleMeasure ℂ
              ⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
                Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖h - fejerMeanLp N h‖ +
            ‖ContinuousMap.toLp 1 circleMeasure ℂ
              ⟨fun t => Pr.eval (fourier (T := (1 : ℝ)) 1 t),
                Pr.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩ - fejerMeanLp N h‖ := by
          rw [norm_sub_rev (fejerMeanLp N h)]
      _ < ε / 2 + ε / 2 := add_lt_add hdistN hPr_close
      _ = ε := add_halves ε

/-! ### `L²` product Fourier coefficients via `fourierBasis` -/

lemma fourierCoeff_mul_L2 (U V : Lp ℂ 2 circleMeasure)
    (hU : ∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) (U : CircleT → ℂ) n = 0)
    (hV : ∀ n : ℤ, n < 0 → fourierCoeff (T := (1 : ℝ)) (V : CircleT → ℂ) n = 0) :
    ∃ h : L1Circle,
      (h : CircleT → ℂ) =ᵐ[circleMeasure] (fun t => (U : CircleT → ℂ) t * (V : CircleT → ℂ) t) ∧
      h ∈ H1Zero ∧
      ∀ m : ℤ, 0 < m →
        fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) m =
          ∑ k ∈ Finset.Ico (0 : ℤ) m,
            fourierCoeff (T := (1 : ℝ)) (U : CircleT → ℂ) (m - k) *
              fourierCoeff (T := (1 : ℝ)) (V : CircleT → ℂ) k := by
  have hmul_int : Integrable (fun t => (U : CircleT → ℂ) t * (V : CircleT → ℂ) t) circleMeasure :=
    (Lp.memLp U).integrable_mul (Lp.memLp V)
  have hmul_mem1 : MemLp (fun t => (U : CircleT → ℂ) t * (V : CircleT → ℂ) t) 1 circleMeasure :=
    (memLp_one_iff_integrable).mpr hmul_int
  let h : L1Circle := hmul_mem1.toLp (fun t => (U : CircleT → ℂ) t * (V : CircleT → ℂ) t)
  have hh_ae : (h : CircleT → ℂ) =ᵐ[circleMeasure]
      (fun t => (U : CircleT → ℂ) t * (V : CircleT → ℂ) t) := hmul_mem1.coeFn_toLp
  have hformula : ∀ m : ℤ,
      fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) m =
        ∑' k : ℤ, fourierCoeff (T := (1 : ℝ)) (U : CircleT → ℂ) (m - k) *
          fourierCoeff (T := (1 : ℝ)) (V : CircleT → ℂ) k := by
    intro m
    let Wfun : CircleT → ℂ := fun t => star ((U : CircleT → ℂ) t) * fourier (T := (1 : ℝ)) m t
    have hW_mem2 : MemLp Wfun 2 circleMeasure := by
      refine (Lp.memLp U).norm.mono' ((Lp.aestronglyMeasurable U).star.mul
        (fourier (T := (1 : ℝ)) m).continuous.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun t => ?_
      simp [Wfun]
    let W : Lp ℂ 2 circleMeasure := hW_mem2.toLp Wfun
    have hW_ae : (W : CircleT → ℂ) =ᵐ[circleMeasure] Wfun := hW_mem2.coeFn_toLp
    have hinner_eq : inner ℂ W V = fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) m := by
      rw [L2.inner_def, congrFun (fourierCoeff_congr_ae hh_ae) m, fourierCoeff]
      refine integral_congr_ae ?_
      filter_upwards [hW_ae] with t ht
      rw [ht]
      simp only [Wfun, RCLike.inner_apply, smul_eq_mul, map_mul]
      have h1 : (starRingEnd ℂ) (star ((U : CircleT → ℂ) t)) = (U : CircleT → ℂ) t := by
        rw [Complex.star_def]; exact Complex.conj_conj _
      have h2 : (starRingEnd ℂ) (fourier (T := (1 : ℝ)) m t) = fourier (T := (1 : ℝ)) (-m) t := by
        rw [fourier_one_neg, Complex.star_def]
      rw [h1, h2]
      ring
    have hinner_basis : ∀ k : ℤ,
        inner ℂ W (fourierBasis (T := (1 : ℝ)) k) =
          fourierCoeff (T := (1 : ℝ)) (U : CircleT → ℂ) (m - k) := by
      intro k
      rw [L2.inner_def, coe_fourierBasis, fourierCoeff]
      refine integral_congr_ae ?_
      filter_upwards [hW_ae, coeFn_fourierLp (T := (1 : ℝ)) 2 k] with t ht1 ht2
      rw [ht1, ht2]
      simp only [Wfun, RCLike.inner_apply, map_mul, smul_eq_mul]
      have h1 : (starRingEnd ℂ) (star ((U : CircleT → ℂ) t)) = (U : CircleT → ℂ) t := by
        rw [Complex.star_def]; exact Complex.conj_conj _
      have h2 : (starRingEnd ℂ) (fourier (T := (1 : ℝ)) m t) = fourier (T := (1 : ℝ)) (-m) t := by
        rw [fourier_one_neg, Complex.star_def]
      have h3 : fourier (T := (1 : ℝ)) k t * fourier (T := (1 : ℝ)) (-m) t =
          fourier (T := (1 : ℝ)) (-(m - k)) t := by
        rw [fourier_one_mul, show k + -m = -(m - k) by ring]
      rw [h1, h2]
      calc fourier (T := (1 : ℝ)) k t * ((U : CircleT → ℂ) t * fourier (T := (1 : ℝ)) (-m) t)
          = (fourier (T := (1 : ℝ)) k t * fourier (T := (1 : ℝ)) (-m) t) * (U : CircleT → ℂ) t := by ring
        _ = fourier (T := (1 : ℝ)) (-(m - k)) t * (U : CircleT → ℂ) t := by rw [h3]
    have hinner_V : ∀ k : ℤ,
        inner ℂ (fourierBasis (T := (1 : ℝ)) k) V =
          fourierCoeff (T := (1 : ℝ)) (V : CircleT → ℂ) k := by
      intro k
      rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
    rw [← hinner_eq, ← (fourierBasis (T := (1 : ℝ))).tsum_inner_mul_inner W V]
    congr 1; ext k
    rw [hinner_basis k, hinner_V k]
  refine ⟨h, hh_ae, ?_, ?_⟩
  · intro m hm
    rw [hformula m]
    have h0 : ∀ k : ℤ, fourierCoeff (T := (1 : ℝ)) (U : CircleT → ℂ) (m - k) *
        fourierCoeff (T := (1 : ℝ)) (V : CircleT → ℂ) k = 0 := by
      intro k
      by_cases hk : k < 0
      · simp [hV k hk]
      · simp [hU (m - k) (by omega)]
    simp_rw [h0]
    exact tsum_zero
  · intro m hm
    rw [hformula m, tsum_eq_sum (s := Finset.Ico (0 : ℤ) m)]
    intro k hk
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    rcases hk with hk | hk
    · rw [hV k hk, mul_zero]
    · rw [hU (m - k) (by omega), zero_mul]

/-! ### Main proximinality theorem: every `x ∈ X` has a minimal `L¹` representative -/

/-- Every `x ∈ X = L¹(𝕋)/H¹₀` admits `g ∈ L¹(𝕋)` with `Q g = x` and `‖g‖₁ = ‖x‖`. -/
theorem exists_minimal_L1_rep (x : HardyQuotient) :
    ∃ g : L1Circle, quotientMap g = x ∧ ‖g‖ = ‖x‖ := by
  obtain ⟨g₀, rfl⟩ := Submodule.Quotient.mk_surjective H1Zero x
  let d : ℝ := ‖(Submodule.Quotient.mk g₀ : HardyQuotient)‖
  -- For each `j : ℕ`, choose a polynomial `p_j` (`p_j(0) = 0`, no unit-circle zeros) with
  -- `‖g₀ + p_j‖₁ < d + 1/(j+1)`.
  have happrox : ∀ j : ℕ, ∃ p : Polynomial ℂ,
      p.eval 0 = 0 ∧ (∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) ∧
      ‖g₀ + ContinuousMap.toLp 1 circleMeasure ℂ
        ⟨fun t => p.eval (fourier (T := (1 : ℝ)) 1 t),
          p.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩‖ < d + 1 / ((j : ℝ) + 1) := by
    intro j
    have hε : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
    obtain ⟨g', hg'q, hg'n⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := H1Zero) g₀) hε
    have hh_mem : g' - g₀ ∈ H1Zero := by
      rw [← Submodule.Quotient.eq]
      exact hg'q
    obtain ⟨p, hp0, hpno, hpclose⟩ := exists_poly_approx_H1Zero hh_mem hε
    refine ⟨p, hp0, hpno, ?_⟩
    let pLp : L1Circle := ContinuousMap.toLp 1 circleMeasure ℂ
      ⟨fun t => p.eval (fourier (T := (1 : ℝ)) 1 t),
        p.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩
    have hsplit : g₀ + pLp = g' - ((g' - g₀) - pLp) := by abel
    calc ‖g₀ + pLp‖ = ‖g' - ((g' - g₀) - pLp)‖ := by rw [hsplit]
      _ ≤ ‖g'‖ + ‖(g' - g₀) - pLp‖ := norm_sub_le _ _
      _ < (d + 1 / (2 * ((j : ℝ) + 1))) + 1 / (2 * ((j : ℝ) + 1)) := add_lt_add hg'n hpclose
      _ = d + 1 / ((j : ℝ) + 1) := by field_simp; ring
  choose p hp0 hpno hpnorm using happrox
  let pC : ℕ → C(CircleT, ℂ) := fun j =>
    ⟨fun t => (p j).eval (fourier (T := (1 : ℝ)) 1 t),
      (p j).continuous.comp (fourier (T := (1 : ℝ)) 1).continuous⟩
  let pLp : ℕ → L1Circle := fun j => ContinuousMap.toLp 1 circleMeasure ℂ (pC j)
  -- Factor each `p j` into `U j * V j` with `‖U j‖₂² = ‖V j‖₂² = ‖pLp j‖₁ ≤ C`.
  have hfac : ∀ j : ℕ, ∃ U V : C(CircleT, ℂ),
      (∀ t, U t * V t = pC j t) ∧
      (∀ t, ‖U t‖ = ‖V t‖) ∧
      (∀ n : ℤ, n ≤ 0 → fourierCoeff (T := (1 : ℝ)) U n = 0) ∧
      (∀ n : ℤ, n < 0 → fourierCoeff (T := (1 : ℝ)) V n = 0) :=
    fun j => factor_poly_no_unit_roots (p j) (hp0 j) (hpno j)
  choose U V hUV hUV_norm hU_van hV_van using hfac
  let C : ℝ := ‖g₀‖ + d + 1
  have hC_nonneg : 0 ≤ C := by positivity
  let R : ℝ := Real.sqrt C
  have hR_sq : R ^ 2 = C := Real.sq_sqrt hC_nonneg
  have hp_norm_le : ∀ j : ℕ, ‖pLp j‖ ≤ C := by
    intro j
    have h1 : ‖g₀ + pLp j‖ ≤ d + 1 := by
      have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hpnorm j]
    calc ‖pLp j‖ = ‖(g₀ + pLp j) - g₀‖ := by abel_nf
      _ ≤ ‖g₀ + pLp j‖ + ‖g₀‖ := norm_sub_le _ _
      _ ≤ C := by linarith
  -- `L²` norm bounds `‖U_j‖₂ ≤ R` and `‖V_j‖₂ ≤ R`.
  let ULp2 : ℕ → Lp ℂ 2 circleMeasure := fun j => ContinuousMap.toLp 2 circleMeasure ℂ (U j)
  let VLp2 : ℕ → Lp ℂ 2 circleMeasure := fun j => ContinuousMap.toLp 2 circleMeasure ℂ (V j)
  have hULp2_le : ∀ j : ℕ, ‖ULp2 j‖ ≤ R := by
    intro j
    have hsq : ‖ULp2 j‖ ^ 2 = ∫ t : CircleT, ‖U j t‖ ^ 2 ∂circleMeasure := by
      have h1 : ‖ULp2 j‖ ^ 2 = (inner ℂ (ULp2 j) (ULp2 j)).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖ULp2 j‖ ^ 2 = (((‖ULp2 j‖ : ℂ) ^ 2)).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (ULp2 j) (ULp2 j))]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (U j)] with t ht
      dsimp only [ULp2]
      rw [ht, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hsq_eq : ∫ t : CircleT, ‖U j t‖ ^ 2 ∂circleMeasure = ‖pLp j‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (pC j)] with t ht
      dsimp only [pLp]; rw [ht, ← hUV j t, norm_mul, hUV_norm j t, sq]
    have hle : ‖ULp2 j‖ ^ 2 ≤ R ^ 2 := by rw [hsq, hsq_eq, hR_sq]; exact hp_norm_le j
    exact le_of_sq_le_sq hle (Real.sqrt_nonneg C)
  have hVLp2_le : ∀ j : ℕ, ‖VLp2 j‖ ≤ R := by
    intro j
    have hsq : ‖VLp2 j‖ ^ 2 = ∫ t : CircleT, ‖V j t‖ ^ 2 ∂circleMeasure := by
      have h1 : ‖VLp2 j‖ ^ 2 = (inner ℂ (VLp2 j) (VLp2 j)).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖VLp2 j‖ ^ 2 = (((‖VLp2 j‖ : ℂ) ^ 2)).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1, L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (VLp2 j) (VLp2 j))]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (V j)] with t ht
      dsimp only [VLp2]
      rw [ht, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hsq_eq : ∫ t : CircleT, ‖V j t‖ ^ 2 ∂circleMeasure = ‖pLp j‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (pC j)] with t ht
      dsimp only [pLp]; rw [ht, ← hUV j t, norm_mul, ← hUV_norm j t, sq]
    have hle : ‖VLp2 j‖ ^ 2 ≤ R ^ 2 := by rw [hsq, hsq_eq, hR_sq]; exact hp_norm_le j
    exact le_of_sq_le_sq hle (Real.sqrt_nonneg C)
  -- Fourier coefficient bounds `|Û_j(n)| ≤ R`, `|V̂_j(n)| ≤ R`, and Parseval partial sum bounds.
  have hUcoeff_le : ∀ j : ℕ, ∀ n : ℤ, ‖fourierCoeff (T := (1 : ℝ)) (U j) n‖ ≤ R := by
    intro j n
    have h1 : fourierCoeff (T := (1 : ℝ)) (U j) n =
        inner ℂ (fourierBasis (T := (1 : ℝ)) n) (ULp2 j) := by
      rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
      exact (congrFun (fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (U j))) n).symm
    rw [h1]
    calc ‖inner ℂ (fourierBasis (T := (1 : ℝ)) n) (ULp2 j)‖
        ≤ ‖fourierBasis (T := (1 : ℝ)) n‖ * ‖ULp2 j‖ := norm_inner_le_norm _ _
      _ = ‖ULp2 j‖ := by rw [(fourierBasis (T := (1 : ℝ))).orthonormal.1 n, one_mul]
      _ ≤ R := hULp2_le j
  have hVcoeff_le : ∀ j : ℕ, ∀ n : ℤ, ‖fourierCoeff (T := (1 : ℝ)) (V j) n‖ ≤ R := by
    intro j n
    have h1 : fourierCoeff (T := (1 : ℝ)) (V j) n =
        inner ℂ (fourierBasis (T := (1 : ℝ)) n) (VLp2 j) := by
      rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
      exact (congrFun (fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (V j))) n).symm
    rw [h1]
    calc ‖inner ℂ (fourierBasis (T := (1 : ℝ)) n) (VLp2 j)‖
        ≤ ‖fourierBasis (T := (1 : ℝ)) n‖ * ‖VLp2 j‖ := norm_inner_le_norm _ _
      _ = ‖VLp2 j‖ := by rw [(fourierBasis (T := (1 : ℝ))).orthonormal.1 n, one_mul]
      _ ≤ R := hVLp2_le j
  -- Extract a subsequence `φ : ℕ → ℕ` converging coordinatewise on all Fourier coefficients via Tychonoff compactness.
  let K : Set ((ℤ → ℂ) × (ℤ → ℂ)) :=
    (Set.univ.pi fun _ : ℤ => Metric.closedBall (0 : ℂ) R) ×ˢ
      (Set.univ.pi fun _ : ℤ => Metric.closedBall (0 : ℂ) R)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_closedBall 0 R).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall 0 R)
  let seq : ℕ → (ℤ → ℂ) × (ℤ → ℂ) :=
    fun j => (fun n => fourierCoeff (T := (1 : ℝ)) (U j) n,
              fun n => fourierCoeff (T := (1 : ℝ)) (V j) n)
  have hseq_mem : ∀ j : ℕ, seq j ∈ K := fun j =>
    ⟨fun n _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hUcoeff_le j n,
     fun n _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hVcoeff_le j n⟩
  obtain ⟨⟨u_seq, v_seq⟩, _, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hseq_mem
  have hu_tend : ∀ n : ℤ, Tendsto (fun r => fourierCoeff (T := (1 : ℝ)) (U (φ r)) n) atTop (𝓝 (u_seq n)) :=
    fun n => (continuous_apply n).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hφ_tend)
  have hv_tend : ∀ n : ℤ, Tendsto (fun r => fourierCoeff (T := (1 : ℝ)) (V (φ r)) n) atTop (𝓝 (v_seq n)) :=
    fun n => (continuous_apply n).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hφ_tend)
  -- `u_seq, v_seq ∈ ℓ²(ℤ, ℂ)` with `u_seq n = 0` (`n ≤ 0`) and `v_seq n = 0` (`n < 0`).
  have hu_van : ∀ n : ℤ, n ≤ 0 → u_seq n = 0 := by
    intro n hn
    have h0 := hu_tend n
    simp_rw [hU_van _ n hn] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hv_van : ∀ n : ℤ, n < 0 → v_seq n = 0 := by
    intro n hn
    have h0 := hv_tend n
    simp_rw [hV_van _ n hn] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hu_mem2 : Memℓp u_seq 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine summable_of_sum_le (c := C) (fun _ => sq_nonneg _) fun F => ?_
    have ht : Tendsto (fun r => ∑ n ∈ F, ‖fourierCoeff (T := (1 : ℝ)) (U (φ r)) n‖ ^ 2)
        atTop (𝓝 (∑ n ∈ F, ‖u_seq n‖ ^ 2)) :=
      tendsto_finsetSum F fun n _ => ((hu_tend n).norm).pow 2
    refine le_of_tendsto ht (Eventually.of_forall fun r => ?_)
    have hsum_le : ∑ n ∈ F, ‖fourierCoeff (T := (1 : ℝ)) (U (φ r)) n‖ ^ 2 ≤ ‖ULp2 (φ r)‖ ^ 2 := by
      let g := (fourierBasis (T := (1 : ℝ))).repr (ULp2 (φ r))
      have hrepr : ∀ n, fourierCoeff (T := (1 : ℝ)) (U (φ r)) n = g n := fun n => by
        rw [fourierBasis_repr]
        exact (congrFun (fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (U (φ r)))) n).symm
      simp_rw [hrepr]
      have htsum : ∑' n : ℤ, ‖g n‖ ^ 2 = ‖ULp2 (φ r)‖ ^ 2 := by
        have h2 : ‖g‖ = ‖ULp2 (φ r)‖ := (fourierBasis (T := (1 : ℝ))).repr.norm_map (ULp2 (φ r))
        have h3 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) g
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h3
        rw [← h2, h3]
      rw [← htsum]
      refine Summable.sum_le_tsum F (fun _ _ => sq_nonneg _) ?_
      have hmem : Memℓp (g : ℤ → ℂ) 2 := lp.memℓp g
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hmem
      simpa using hmem
    exact hsum_le.trans (by
      have := hULp2_le (φ r)
      nlinarith [norm_nonneg (ULp2 (φ r)), Real.sqrt_nonneg C, hR_sq])
  have hv_mem2 : Memℓp v_seq 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine summable_of_sum_le (c := C) (fun _ => sq_nonneg _) fun F => ?_
    have ht : Tendsto (fun r => ∑ n ∈ F, ‖fourierCoeff (T := (1 : ℝ)) (V (φ r)) n‖ ^ 2)
        atTop (𝓝 (∑ n ∈ F, ‖v_seq n‖ ^ 2)) :=
      tendsto_finsetSum F fun n _ => ((hv_tend n).norm).pow 2
    refine le_of_tendsto ht (Eventually.of_forall fun r => ?_)
    have hsum_le : ∑ n ∈ F, ‖fourierCoeff (T := (1 : ℝ)) (V (φ r)) n‖ ^ 2 ≤ ‖VLp2 (φ r)‖ ^ 2 := by
      let g := (fourierBasis (T := (1 : ℝ))).repr (VLp2 (φ r))
      have hrepr : ∀ n, fourierCoeff (T := (1 : ℝ)) (V (φ r)) n = g n := fun n => by
        rw [fourierBasis_repr]
        exact (congrFun (fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (V (φ r)))) n).symm
      simp_rw [hrepr]
      have htsum : ∑' n : ℤ, ‖g n‖ ^ 2 = ‖VLp2 (φ r)‖ ^ 2 := by
        have h2 : ‖g‖ = ‖VLp2 (φ r)‖ := (fourierBasis (T := (1 : ℝ))).repr.norm_map (VLp2 (φ r))
        have h3 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) g
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h3
        rw [← h2, h3]
      rw [← htsum]
      refine Summable.sum_le_tsum F (fun _ _ => sq_nonneg _) ?_
      have hmem : Memℓp (g : ℤ → ℂ) 2 := lp.memℓp g
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hmem
      simpa using hmem
    exact hsum_le.trans (by
      have := hVLp2_le (φ r)
      nlinarith [norm_nonneg (VLp2 (φ r)), Real.sqrt_nonneg C, hR_sq])
  -- Reconstruct `U_lim, V_lim ∈ L²(𝕋)` and `h = U_lim * V_lim ∈ H¹₀`.
  let U_lim : Lp ℂ 2 circleMeasure := (fourierBasis (T := (1 : ℝ))).repr.symm ⟨u_seq, hu_mem2⟩
  let V_lim : Lp ℂ 2 circleMeasure := (fourierBasis (T := (1 : ℝ))).repr.symm ⟨v_seq, hv_mem2⟩
  have hU_lim_coeff : ∀ n : ℤ, fourierCoeff (T := (1 : ℝ)) (U_lim : CircleT → ℂ) n = u_seq n := by
    intro n; rw [← fourierBasis_repr]
    change ((fourierBasis (T := (1 : ℝ))).repr U_lim : ℤ → ℂ) n = u_seq n; simp [U_lim]
  have hV_lim_coeff : ∀ n : ℤ, fourierCoeff (T := (1 : ℝ)) (V_lim : CircleT → ℂ) n = v_seq n := by
    intro n; rw [← fourierBasis_repr]
    change ((fourierBasis (T := (1 : ℝ))).repr V_lim : ℤ → ℂ) n = v_seq n; simp [V_lim]
  obtain ⟨h, _, hh_mem, hh_pos⟩ := fourierCoeff_mul_L2 U_lim V_lim
    (fun n hn => by rw [hU_lim_coeff n]; exact hu_van n hn)
    (fun n hn => by rw [hV_lim_coeff n]; exact hv_van n hn)
  -- For every `m : ℤ`, `fourierCoeff (pLp (φ r)) m → fourierCoeff h m`.
  have hp_coeff_tend : ∀ m : ℤ,
      Tendsto (fun r => fourierCoeff (T := (1 : ℝ)) (pLp (φ r) : CircleT → ℂ) m)
        atTop (𝓝 (fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) m)) := by
    intro m
    have hcoeff_r : ∀ r : ℕ,
        fourierCoeff (T := (1 : ℝ)) (pLp (φ r) : CircleT → ℂ) m =
          if 0 < m then
            ∑ k ∈ Finset.Ico (0 : ℤ) m,
              fourierCoeff (T := (1 : ℝ)) (U (φ r)) (m - k) *
                fourierCoeff (T := (1 : ℝ)) (V (φ r)) k
          else 0 := by
      intro r
      obtain ⟨hr, hr_ae, hr_mem, hr_pos⟩ := fourierCoeff_mul_L2 (ULp2 (φ r)) (VLp2 (φ r))
        (fun n hn => by
          rw [congrFun (fourierCoeff_congr_ae
            (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (U (φ r)))) n]
          exact hU_van (φ r) n hn)
        (fun n hn => by
          rw [congrFun (fourierCoeff_congr_ae
            (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (V (φ r)))) n]
          exact hV_van (φ r) n hn)
      have hp_eq_hr : (pLp (φ r) : CircleT → ℂ) =ᵐ[circleMeasure] (hr : CircleT → ℂ) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (pC (φ r)),
          hr_ae,
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (U (φ r)),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (V (φ r))] with t ht1 ht2 ht3 ht4
        dsimp only [pLp, ULp2, VLp2] at ht1 ht2 ht3 ht4 ⊢
        rw [ht1, ht2, ht3, ht4, hUV (φ r) t]
      rw [congrFun (fourierCoeff_congr_ae hp_eq_hr) m]
      by_cases hm : 0 < m
      · simp only [hm, ↓reduceIte]
        rw [hr_pos m hm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [congrFun (fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (U (φ r)))) (m - k),
          congrFun (fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (V (φ r)))) k]
      · simp only [hm, ↓reduceIte]
        exact hr_mem m (by omega)
    simp_rw [hcoeff_r]
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceIte]
      rw [hh_pos m hm]
      refine tendsto_finsetSum _ fun k _ => ?_
      rw [hU_lim_coeff (m - k), hV_lim_coeff k]
      exact (hu_tend (m - k)).mul (hv_tend k)
    · simp only [hm, ↓reduceIte]
      rw [hh_mem m (by omega)]
      exact tendsto_const_nhds
  -- For every fixed `N ≥ 1`, `‖fejerMeanLp N (g₀ + h)‖ ≤ d`.
  have hmean_le : ∀ N : ℕ, 0 < N → ‖fejerMeanLp N (g₀ + h)‖ ≤ d := by
    intro N hN
    have hmean_tend : Tendsto (fun r => fejerMeanLp N (g₀ + pLp (φ r)))
        atTop (𝓝 (fejerMeanLp N (g₀ + h))) := by
      have hdecomp : ∀ f : L1Circle, fejerMeanLp N f =
          ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            (fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (f : CircleT → ℂ) k) • fourierLp1 1 k := by
        intro f
        rw [fejerMeanLp, fejerMean, map_sum]
        refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
      simp_rw [hdecomp]
      refine tendsto_finsetSum _ fun k _ => ?_
      have hc : Tendsto (fun r => fourierCoeff (T := (1 : ℝ)) ((g₀ + pLp (φ r) : L1Circle) : CircleT → ℂ) k)
          atTop (𝓝 (fourierCoeff (T := (1 : ℝ)) ((g₀ + h : L1Circle) : CircleT → ℂ) k)) := by
        have hadd : ∀ f : L1Circle,
            fourierCoeff (T := (1 : ℝ)) ((g₀ + f : L1Circle) : CircleT → ℂ) k =
              fourierCoeff (T := (1 : ℝ)) (g₀ : CircleT → ℂ) k +
                fourierCoeff (T := (1 : ℝ)) (f : CircleT → ℂ) k :=
          fun f => map_add (fourierCoeffCLM k) g₀ f
        simp_rw [hadd]
        exact tendsto_const_nhds.add (hp_coeff_tend k)
      exact (hc.const_mul (fejerWeight N k)).smul_const (fourierLp1 1 k)
    have hbound_r : ∀ r : ℕ, ‖fejerMeanLp N (g₀ + pLp (φ r))‖ ≤ d + 1 / ((φ r : ℝ) + 1) := fun r =>
      (norm_fejerMeanLp_le hN (g₀ + pLp (φ r))).trans (hpnorm (φ r)).le
    have hrhs_tend : Tendsto (fun r => d + 1 / ((φ r : ℝ) + 1)) atTop (𝓝 d) := by
      have hdiv : Tendsto (fun r : ℕ => 1 / ((φ r : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    exact le_of_tendsto_of_tendsto hmean_tend.norm hrhs_tend (Eventually.of_forall hbound_r)
  -- Take `N → ∞`: `fejerMeanLp N (g₀ + h) → g₀ + h` gives `‖g₀ + h‖ ≤ d`.
  have hnorm_le : ‖g₀ + h‖ ≤ d :=
    le_of_tendsto (tendsto_fejerMeanLp (g₀ + h)).norm
      (by filter_upwards [eventually_gt_atTop 0] with N hN; exact hmean_le N hN)
  have hq_eq : quotientMap (g₀ + h) = Submodule.Quotient.mk g₀ := by
    change Submodule.Quotient.mk (p := H1Zero) (g₀ + h) = Submodule.Quotient.mk g₀
    rw [Submodule.Quotient.eq]
    have : g₀ + h - g₀ = h := by abel
    rw [this]
    exact hh_mem
  refine ⟨g₀ + h, hq_eq, le_antisymm hnorm_le ?_⟩
  calc d = ‖quotientMap (g₀ + h)‖ := by rw [hq_eq]
    _ ≤ ‖g₀ + h‖ := Submodule.Quotient.norm_mk_le H1Zero (g₀ + h)

end ComplexHardyQuotient
