/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ComplexHardyQuotient.Fejer
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit false

/-!
# Isometric Dual Identification `X* ≅ H∞`

Proves Item `D` (`dual_isometry_HInfty_and_explicitOpT0`) completely self-contained via the Fejér
kernel and Mathlib's `fourierBasis` (zero Hahn–Banach, zero weak-* compactness, zero `L¹* = L∞`):
1. `H¹₀` is closed in `L¹(𝕋)`.
2. The pairing `Φ f (Q g) = ∫ f g dm` is a complex-linear isometric isomorphism `H∞ ≃ₗᵢ[ℂ] X*`.
3. `T₀(Q g) = (∫ g dm, ∫ z g dm)` defines a bounded operator `X → ℓ₂²(ℂ)`.
-/

@[expose] public section

namespace ComplexHardyQuotient

open MeasureTheory AddCircle Filter Topology

/-! ### `L∞`–`L¹` pairing and boundedness on `X` -/

lemma ae_norm_le_LInfty (f : LInftyCircle) :
    ∀ᵐ t : CircleT ∂circleMeasure, ‖(f : CircleT → ℂ) t‖ ≤ ‖f‖ := by
  have htop : eLpNorm (f : CircleT → ℂ) ⊤ circleMeasure = eLpNormEssSup (f : CircleT → ℂ) circleMeasure :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
  have hne : eLpNormEssSup (f : CircleT → ℂ) circleMeasure ≠ ⊤ := by
    rw [← htop]
    exact Lp.eLpNorm_ne_top f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : CircleT → ℂ)) (μ := circleMeasure)] with t ht
  rw [Lp.norm_def, htop]
  have hreal := ENNReal.toReal_mono hne ht
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hreal

lemma integrable_LInfty_mul_L1 (f : LInftyCircle) (g : L1Circle) :
    Integrable (fun t : CircleT => (f : CircleT → ℂ) t * (g : CircleT → ℂ) t) circleMeasure :=
  ((Lp.memLp g).integrable le_rfl).bdd_mul (Lp.aestronglyMeasurable f) (ae_norm_le_LInfty f)

lemma norm_integral_LInfty_mul_L1_le (f : LInftyCircle) (g : L1Circle) :
    ‖∫ t : CircleT, (f : CircleT → ℂ) t * (g : CircleT → ℂ) t ∂circleMeasure‖ ≤ ‖f‖ * ‖g‖ := by
  calc ‖∫ t : CircleT, (f : CircleT → ℂ) t * (g : CircleT → ℂ) t ∂circleMeasure‖
      ≤ ∫ t : CircleT, ‖(f : CircleT → ℂ) t * (g : CircleT → ℂ) t‖ ∂circleMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : CircleT, ‖f‖ * ‖(g : CircleT → ℂ) t‖ ∂circleMeasure := by
        refine integral_mono_ae (integrable_LInfty_mul_L1 f g).norm
          (((Lp.memLp g).integrable le_rfl).norm.const_mul ‖f‖) ?_
        filter_upwards [ae_norm_le_LInfty f] with t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ = ‖f‖ * ∫ t : CircleT, ‖(g : CircleT → ℂ) t‖ ∂circleMeasure := integral_const_mul _ _
    _ = ‖f‖ * ‖g‖ := by rw [L1.norm_eq_integral_norm]

/-- Continuous linear functional `g ↦ ∫ f g dm` on `L¹(𝕋)` induced by `f ∈ L∞(𝕋)`. -/
noncomputable def pairL1 (f : LInftyCircle) : L1Circle →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ t : CircleT, (f : CircleT → ℂ) t * (g : CircleT → ℂ) t ∂circleMeasure
      map_add' := fun g₁ g₂ => by
        have hae : (fun t => (f : CircleT → ℂ) t * ((g₁ + g₂ : L1Circle) : CircleT → ℂ) t)
            =ᵐ[circleMeasure]
            fun t => (f : CircleT → ℂ) t * (g₁ : CircleT → ℂ) t +
              (f : CircleT → ℂ) t * (g₂ : CircleT → ℂ) t := by
          filter_upwards [Lp.coeFn_add g₁ g₂] with t ht
          exact (congrArg ((f : CircleT → ℂ) t * ·) ht).trans (mul_add _ _ _)
        rw [integral_congr_ae hae,
          integral_add (integrable_LInfty_mul_L1 f g₁) (integrable_LInfty_mul_L1 f g₂)]
      map_smul' := fun c g => by
        have hae : (fun t => (f : CircleT → ℂ) t * ((c • g : L1Circle) : CircleT → ℂ) t)
            =ᵐ[circleMeasure]
            fun t => c • ((f : CircleT → ℂ) t * (g : CircleT → ℂ) t) := by
          filter_upwards [Lp.coeFn_smul c g] with t ht
          simp [ht, smul_eq_mul, mul_left_comm]
        rw [integral_congr_ae hae, integral_smul]
        rfl }
    ‖f‖
    (norm_integral_LInfty_mul_L1_le f)

lemma pairL1_apply (f : LInftyCircle) (g : L1Circle) :
    pairL1 f g = ∫ t : CircleT, (f : CircleT → ℂ) t * (g : CircleT → ℂ) t ∂circleMeasure := rfl

lemma norm_pairL1_le (f : LInftyCircle) : ‖pairL1 f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

lemma pairL1_fourierLp1 (f : LInftyCircle) (n : ℤ) :
    pairL1 f (fourierLp1 1 n) = fourierCoeff (T := (1 : ℝ)) (f : CircleT → ℂ) (-n) := by
  rw [pairL1_apply, fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [fourierLp1_coeFn 1 n] with t ht
  rw [ht, neg_neg, smul_eq_mul, mul_comm]

lemma pairL1_eq_zero_of_mem_H1Zero (f : HInfty) {h : L1Circle} (hh : h ∈ H1Zero) :
    pairL1 f.1 h = 0 := by
  have hmean : ∀ N : ℕ, pairL1 f.1 (fejerMeanLp N h) = 0 := by
    intro N
    let S : Finset ℤ := Finset.filter (fun k : ℤ => 0 < k) (Finset.Ioo (-(N : ℤ)) (N : ℤ))
    have hC : fejerMean N h =
        ∑ k ∈ S,
          (fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) k) •
            fourier (T := (1 : ℝ)) k := by
      ext t
      simp only [fejerMean, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : ℤ => 0 < k) _)]
      intro k hk hkn
      simp only [Finset.mem_filter, not_and, not_lt] at hkn
      rw [hh k (hkn hk), mul_zero, zero_mul]
    have hLp : fejerMeanLp N h =
        ∑ k ∈ S,
          (fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) k) •
            fourierLp1 1 k := by
      rw [fejerMeanLp, hC, map_sum]
      refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
    rw [hLp, map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [map_smul, pairL1_fourierLp1, f.2 (-k) (by have := (Finset.mem_filter.mp hk).2; omega),
      smul_zero]
  have ht : Tendsto (fun N => pairL1 f.1 (fejerMeanLp N h)) atTop (𝓝 (pairL1 f.1 h)) :=
    (pairL1 f.1).continuous.continuousAt.tendsto.comp (tendsto_fejerMeanLp h)
  simp_rw [hmean] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The canonical pairing `Φ : H∞ → X*` given by `Φ f (Q g) = ∫ f g dm`. -/
noncomputable def dualMap (f : HInfty) : StrongDual ℂ HardyQuotient :=
  liftToQuotient (pairL1 f.1) fun _ hh => pairL1_eq_zero_of_mem_H1Zero f hh

lemma dualMap_quotientMap (f : HInfty) (g : L1Circle) :
    dualMap f (quotientMap g) =
      ∫ t : CircleT, (f : CircleT → ℂ) t * (g : CircleT → ℂ) t ∂circleMeasure := rfl

lemma norm_dualMap_le (f : HInfty) : ‖dualMap f‖ ≤ ‖f‖ :=
  (norm_liftToQuotient_le _ _).trans (norm_pairL1_le f.1)

/-- `dualMap` as a complex-linear map `H∞ →ₗ[ℂ] X*`. -/
noncomputable def dualMapLM : HInfty →ₗ[ℂ] StrongDual ℂ HardyQuotient where
  toFun := dualMap
  map_add' f₁ f₂ := by
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective H1Zero x
    change dualMap (f₁ + f₂) (quotientMap g) =
      dualMap f₁ (quotientMap g) + dualMap f₂ (quotientMap g)
    rw [dualMap_quotientMap, dualMap_quotientMap, dualMap_quotientMap]
    have hae : (fun t => ((f₁.1 + f₂.1 : LInftyCircle) : CircleT → ℂ) t * (g : CircleT → ℂ) t)
        =ᵐ[circleMeasure]
        fun t => (f₁.1 : CircleT → ℂ) t * (g : CircleT → ℂ) t +
          (f₂.1 : CircleT → ℂ) t * (g : CircleT → ℂ) t := by
      filter_upwards [Lp.coeFn_add f₁.1 f₂.1] with t ht
      exact (congrArg (· * (g : CircleT → ℂ) t) ht).trans (add_mul _ _ _)
    exact (integral_congr_ae hae).trans
      (integral_add (integrable_LInfty_mul_L1 f₁.1 g) (integrable_LInfty_mul_L1 f₂.1 g))
  map_smul' c f := by
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective H1Zero x
    change dualMap (c • f) (quotientMap g) = c • dualMap f (quotientMap g)
    rw [dualMap_quotientMap, dualMap_quotientMap]
    have hae : (fun t => ((c • f.1 : LInftyCircle) : CircleT → ℂ) t * (g : CircleT → ℂ) t)
        =ᵐ[circleMeasure]
        fun t => c • ((f.1 : CircleT → ℂ) t * (g : CircleT → ℂ) t) := by
      filter_upwards [Lp.coeFn_smul c f.1] with t ht
      simp [ht, smul_eq_mul, mul_assoc]
    exact (integral_congr_ae hae).trans (integral_smul c _)

lemma dualMap_injective : Function.Injective dualMap := by
  intro f₁ f₂ hEq
  have hdiff : dualMap (f₁ - f₂) = 0 := by
    change dualMapLM (f₁ - f₂) = 0
    rw [map_sub, sub_eq_zero]
    exact hEq
  have hmem1 : MemLp ((f₁ - f₂).1 : CircleT → ℂ) 1 circleMeasure :=
    (Lp.memLp (f₁ - f₂).1).mono_exponent le_top
  let g₁ : L1Circle := hmem1.toLp ((f₁ - f₂).1 : CircleT → ℂ)
  have hg₁_ae : (g₁ : CircleT → ℂ) =ᵐ[circleMeasure] ((f₁ - f₂).1 : CircleT → ℂ) :=
    hmem1.coeFn_toLp
  have hcoeff : ∀ n : ℤ, fourierCoeff (T := (1 : ℝ)) (g₁ : CircleT → ℂ) n = 0 := by
    intro n
    rw [congrFun (fourierCoeff_congr_ae hg₁_ae) n]
    by_cases hn : n < 0
    · exact (f₁ - f₂).2 n hn
    · have h0 : dualMap (f₁ - f₂) (quotientMap (fourierLp1 1 (-n))) = 0 := by
        rw [hdiff]; rfl
      have h1 : dualMap (f₁ - f₂) (quotientMap (fourierLp1 1 (-n))) =
          fourierCoeff (T := (1 : ℝ)) ((f₁ - f₂).1 : CircleT → ℂ) n := by
        simpa [dualMap, liftToQuotient_quotientMap] using pairL1_fourierLp1 (f₁ - f₂).1 (-n)
      rw [← h1, h0]
  have hg₁_zero : g₁ = 0 := eq_zero_of_fourierCoeff_eq_zero hcoeff
  have hae_zero : ((f₁ - f₂).1 : CircleT → ℂ) =ᵐ[circleMeasure] 0 := by
    filter_upwards [hg₁_ae, Lp.coeFn_zero ℂ 1 circleMeasure] with t ht1 ht2
    rw [← ht1, hg₁_zero]
    exact ht2
  have hsub : f₁ - f₂ = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hae_zero, Lp.coeFn_zero ℂ ⊤ circleMeasure] with t ht1 ht2
    change ((f₁ - f₂).1 : CircleT → ℂ) t = ((0 : LInftyCircle) : CircleT → ℂ) t
    dsimp only [Pi.zero_apply] at ht1 ht2
    rw [ht1, ht2]
  exact sub_eq_zero.mp hsub

/-! ### Surjectivity and reverse norm bound via Fejér means and `fourierBasis` -/

lemma dualMap_surjective_with_bound (Λ : StrongDual ℂ HardyQuotient) :
    ∃ f : HInfty, dualMap f = Λ ∧ ‖f‖ ≤ ‖Λ‖ := by
  let M : ℝ := ‖Λ‖
  have hM : 0 ≤ M := norm_nonneg Λ
  let c : ℤ → ℂ := fun k => if 0 ≤ k then Λ (quotientMap (fourierLp1 1 (-k))) else 0
  let p : ℕ → C(CircleT, ℂ) := fun N =>
    ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (fejerWeight N k * c k) • fourier (T := (1 : ℝ)) k
  -- Step 1: Pointwise bound `‖p N t‖ ≤ M` for all `N ≥ 1` and `t : CircleT`.
  have hp_bound : ∀ {N : ℕ}, 0 < N → ∀ t : CircleT, ‖p N t‖ ≤ M := by
    intro N hN t
    let Kshift : C(CircleT, ℂ) :=
      ⟨fun s => fejerKernel N (t - s), (fejerKernel N).continuous.comp (continuous_const.sub continuous_id)⟩
    let kLp : L1Circle := ContinuousMap.toLp 1 circleMeasure ℂ Kshift
    have hK_eq : Kshift =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (fejerWeight N k * fourier (T := (1 : ℝ)) k t) • fourier (T := (1 : ℝ)) (-k) := by
      ext s
      simp only [Kshift, ContinuousMap.coe_mk, fejerKernel_apply, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fourier_one_sub]
      ring
    have hkLp_eq : kLp =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (fejerWeight N k * fourier (T := (1 : ℝ)) k t) • fourierLp1 1 (-k) := by
      rw [show kLp = ContinuousMap.toLp 1 circleMeasure ℂ Kshift from rfl, hK_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
    have hΛ_kLp : Λ (quotientMap kLp) = p N t := by
      rw [hkLp_eq, map_sum, map_sum]
      simp only [p, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hk : 0 ≤ k
      · simp only [c, hk, ↓reduceIte]; ring
      · simp only [c, hk, ↓reduceIte, mul_zero, zero_mul]
        have hmem : fourierLp1 1 (-k) ∈ H1Zero := fourierLp1_mem_H1Zero (by omega)
        have hq0 : quotientMap (fourierLp1 1 (-k)) = 0 :=
          (Submodule.Quotient.mk_eq_zero H1Zero).mpr hmem
        rw [hq0, map_zero, mul_zero]
    have hfejer_neg : ∀ u : CircleT, fejerKernel N (-u) = fejerKernel N u := by
      intro u
      have h1 : fejerKernel N (-u) = star (fejerKernel N u) := by
        simp only [fejerKernel_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun k _ => ?_
        have hre : star (fejerWeight N k) = fejerWeight N k := by
          unfold fejerWeight
          split_ifs <;> simp
        rw [hre, ← fourier_one_neg]
        have hfou : fourier (T := (1 : ℝ)) k (-u) = fourier (T := (1 : ℝ)) (-k) u := by
          rw [fourier_apply, fourier_apply, smul_neg, neg_smul]
        rw [hfou, mul_comm]
      rw [h1]
      have him : (fejerKernel N u).im = 0 := (fejerKernel_nonneg hN u).2
      exact Complex.ext (by simp) (by simp [him])
    have hkLp_norm : ‖kLp‖ = 1 := by
      rw [L1.norm_eq_integral_norm]
      have hae : (fun s : CircleT => ‖(kLp : CircleT → ℂ) s‖) =ᵐ[circleMeasure]
          fun s => ‖fejerKernel N (s - t)‖ := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure Kshift] with s hs
        dsimp only [kLp]
        rw [hs]
        change ‖fejerKernel N (t - s)‖ = ‖fejerKernel N (s - t)‖
        rw [show t - s = -(s - t) from (neg_sub s t).symm, hfejer_neg]
      rw [integral_congr_ae hae, integral_sub_right_eq_self (fun s => ‖fejerKernel N s‖) t,
        integral_norm_fejerKernel hN]
    calc ‖p N t‖ = ‖Λ (quotientMap kLp)‖ := by rw [hΛ_kLp]
      _ ≤ M * ‖quotientMap kLp‖ := Λ.le_opNorm _
      _ ≤ M * ‖kLp‖ := mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le H1Zero kLp) hM
      _ = M := by rw [hkLp_norm, mul_one]
  -- Step 2: Parseval gives `∑_{k ∈ F} ‖c k‖² ≤ M²` for every finite `F : Finset ℤ`, so `Memℓp c 2`.
  have hparseval : ∀ {N : ℕ}, 0 < N →
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ‖fejerWeight N k * c k‖ ^ 2 ≤ M ^ 2 := by
    intro N hN
    let pLp2 : Lp ℂ 2 circleMeasure :=
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (fejerWeight N k * c k) • fourierLp1 2 k
    have hnorm_orth : ‖pLp2‖ ^ 2 =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ‖fejerWeight N k * c k‖ ^ 2 := by
      have hC : ((‖pLp2‖ ^ 2 : ℝ) : ℂ) =
          ((∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ‖fejerWeight N k * c k‖ ^ 2 : ℝ) : ℂ) := by
        have hinner : inner ℂ pLp2 pLp2 = ((‖pLp2‖ ^ 2 : ℝ) : ℂ) := by
          simp
        rw [← hinner]
        simp only [pLp2, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        have horth := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))
        push_cast
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_eq_single k]
        · rw [show fourierLp1 2 k = fourierLp 2 k from rfl, horth k k]
          simp only [↓reduceIte, mul_one]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        · intro l _ hlk
          rw [show fourierLp1 2 l = fourierLp 2 l from rfl,
            show fourierLp1 2 k = fourierLp 2 k from rfl, horth l k]
          simp [hlk]
        · intro h; exact absurd hk h
      exact Complex.ofReal_injective hC
    have hpLp2_eq : pLp2 = ContinuousMap.toLp 2 circleMeasure ℂ (p N) := by
      simp only [pLp2, p, map_sum, map_smul]
    have hpLp2_le : ‖pLp2‖ ≤ M := by
      have h := Lp.norm_le_of_ae_bound (f := pLp2) hM (by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure (p N)] with t ht
        rw [hpLp2_eq, ht]
        exact hp_bound hN t)
      simpa [measureUnivNNReal] using h
    rw [← hnorm_orth]
    exact sq_le_sq' (by linarith [norm_nonneg pLp2]) hpLp2_le
  have hsum_fin : ∀ F : Finset ℤ, ∑ k ∈ F, ‖c k‖ ^ 2 ≤ M ^ 2 := by
    intro F
    have htend : Tendsto (fun N : ℕ => ∑ k ∈ F, ‖fejerWeight N k * c k‖ ^ 2)
        atTop (𝓝 (∑ k ∈ F, ‖c k‖ ^ 2)) := by
      refine tendsto_finsetSum F fun k _ => ?_
      have h1 : Tendsto (fun N => ‖fejerWeight N k * c k‖ ^ 2) atTop (𝓝 (‖(1 : ℂ) * c k‖ ^ 2)) :=
        (((tendsto_fejerWeight k).mul_const (c k)).norm).pow 2
      simpa using h1
    have hle : ∀ᶠ N : ℕ in atTop, ∑ k ∈ F, ‖fejerWeight N k * c k‖ ^ 2 ≤ M ^ 2 := by
      let B : ℕ := F.sup Int.natAbs + 1
      filter_upwards [eventually_ge_atTop B] with N hN
      have hNpos : 0 < N := by omega
      have hsub : F ⊆ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
        intro k hk
        have hleB : k.natAbs < B := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hk)
        simp only [Finset.mem_Ioo]
        omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans
        (hparseval hNpos)
    exact le_of_tendsto htend hle
  have hmem2 : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_sum_le (fun _ => sq_nonneg _) hsum_fin
  -- Step 3: Reconstruct `f₂ ∈ L²(𝕋)` via `fourierBasis.repr.symm` and promote to `f ∈ H∞`.
  let f₂ : Lp ℂ 2 circleMeasure := (fourierBasis (T := (1 : ℝ))).repr.symm ⟨c, hmem2⟩
  have hf₂_coeff : ∀ k : ℤ, fourierCoeff (T := (1 : ℝ)) (f₂ : CircleT → ℂ) k = c k := by
    intro k
    rw [← fourierBasis_repr]
    change ((fourierBasis (T := (1 : ℝ))).repr f₂ : ℤ → ℂ) k = c k
    simp [f₂]
  have hf₂_mem1 : MemLp (f₂ : CircleT → ℂ) 1 circleMeasure :=
    (Lp.memLp f₂).mono_exponent (by norm_num : (1 : ENNReal) ≤ 2)
  let f₁ : L1Circle := hf₂_mem1.toLp (f₂ : CircleT → ℂ)
  have hf₁_ae : (f₁ : CircleT → ℂ) =ᵐ[circleMeasure] (f₂ : CircleT → ℂ) := hf₂_mem1.coeFn_toLp
  have hf₁_coeff : ∀ k : ℤ, fourierCoeff (T := (1 : ℝ)) (f₁ : CircleT → ℂ) k = c k := by
    intro k
    rw [congrFun (fourierCoeff_congr_ae hf₁_ae) k]
    exact hf₂_coeff k
  have hmean_eq : ∀ N : ℕ, fejerMean N f₁ = p N := by
    intro N
    ext t
    simp [fejerMean_apply, p, hf₁_coeff]
  -- Extract an a.e. convergent subsequence of `fejerMeanLp N f₁ → f₁` to get `‖f₁ t‖ ≤ M` a.e.
  have htend_eLp : Tendsto (fun N : ℕ =>
      eLpNorm ((fun t => p N t) - (f₁ : CircleT → ℂ)) 1 circleMeasure) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N : ℕ => ‖fejerMeanLp N f₁ - f₁‖) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_fejerMeanLp f₁).sub_const f₁).norm
    have hENN : Tendsto (fun N : ℕ => ENNReal.ofReal ‖fejerMeanLp N f₁ - f₁‖) atTop (𝓝 0) := by
      have h0 : ENNReal.ofReal (0 : ℝ) = 0 := ENNReal.ofReal_zero
      rw [← h0]
      exact (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hnorm
    refine hENN.congr fun N => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (fejerMeanLp N f₁) f₁,
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerMean N f₁)] with t ht1 ht2
    rw [ht1, Pi.sub_apply, Pi.sub_apply]
    dsimp only [fejerMeanLp]
    rw [ht2, hmean_eq N]
  have htend_meas : TendstoInMeasure circleMeasure (fun N t => p N t) atTop (f₁ : CircleT → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) one_ne_zero (by norm_num) htend_eLp
  obtain ⟨ns, hns_mono, hns_ae⟩ := htend_meas.exists_seq_tendsto_ae
  have hf₁_bound : ∀ᵐ t : CircleT ∂circleMeasure, ‖(f₁ : CircleT → ℂ) t‖ ≤ M := by
    filter_upwards [hns_ae] with t ht
    have hnorm_t : Tendsto (fun r => ‖p (ns r) t‖) atTop (𝓝 ‖(f₁ : CircleT → ℂ) t‖) := ht.norm
    have hle_t : ∀ᶠ r : ℕ in atTop, ‖p (ns r) t‖ ≤ M := by
      filter_upwards [hns_mono.tendsto_atTop.eventually (eventually_gt_atTop 0)] with r hr
      exact hp_bound hr t
    exact le_of_tendsto hnorm_t hle_t
  have hf_memTop : MemLp (f₁ : CircleT → ℂ) ⊤ circleMeasure :=
    memLp_top_of_bound (Lp.aestronglyMeasurable f₁) M hf₁_bound
  let fTop : LInftyCircle := hf_memTop.toLp (f₁ : CircleT → ℂ)
  have hfTop_ae : (fTop : CircleT → ℂ) =ᵐ[circleMeasure] (f₁ : CircleT → ℂ) := hf_memTop.coeFn_toLp
  have hfTop_mem : fTop ∈ HInfty := by
    intro k hk
    rw [congrFun (fourierCoeff_congr_ae hfTop_ae) k, hf₁_coeff k]
    have hnot : ¬ (0 ≤ k) := by omega
    simp [c, hnot]
  let f : HInfty := ⟨fTop, hfTop_mem⟩
  have hf_norm : ‖f‖ ≤ M := by
    change ‖fTop‖ ≤ M
    have h := Lp.norm_le_of_ae_bound (f := fTop) hM (by
      filter_upwards [hfTop_ae, hf₁_bound] with t ht1 ht2
      rw [ht1]
      exact ht2)
    simpa using h
  -- Step 4: Verify `dualMap f = Λ` on the dense span of `{fourierLp1 1 n}`.
  have hEq : dualMap f = Λ := by
    have hcomp : (dualMap f).comp quotientMap = Λ.comp quotientMap := by
      have heq_on : ∀ g ∈ Submodule.span ℂ (Set.range (fourierLp1 1)),
          ((dualMap f).comp quotientMap) g = (Λ.comp quotientMap) g := by
        intro g hg
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨n, rfl⟩
          simp only [ContinuousLinearMap.comp_apply]
          change dualMap f (quotientMap (fourierLp1 1 n)) = Λ (quotientMap (fourierLp1 1 n))
          have hpair : dualMap f (quotientMap (fourierLp1 1 n)) =
              fourierCoeff (T := (1 : ℝ)) (fTop : CircleT → ℂ) (-n) :=
            pairL1_fourierLp1 fTop n
          rw [hpair, congrFun (fourierCoeff_congr_ae hfTop_ae) (-n), hf₁_coeff (-n)]
          by_cases hn : 0 ≤ -n
          · simp only [c, hn, ↓reduceIte, neg_neg]
          · simp only [c, hn, ↓reduceIte]
            have hmem : fourierLp1 1 n ∈ H1Zero := fourierLp1_mem_H1Zero (by omega)
            have hq0 : quotientMap (fourierLp1 1 n) = 0 :=
              (Submodule.Quotient.mk_eq_zero H1Zero).mpr hmem
            rw [hq0, map_zero]
        · simp
        · intro x y _ _ hx hy
          simp only [ContinuousLinearMap.comp_apply] at hx hy ⊢
          rw [map_add, map_add, map_add, hx, hy]
        · intro a x _ hx
          simp only [ContinuousLinearMap.comp_apply] at hx ⊢
          rw [map_smul, map_smul, map_smul, hx]
      refine ContinuousLinearMap.ext fun g => ?_
      have hcl : ((dualMap f).comp quotientMap - Λ.comp quotientMap) g = 0 := by
        have hker : Submodule.span ℂ (Set.range (fourierLp1 1)) ≤
            LinearMap.ker ((dualMap f).comp quotientMap - Λ.comp quotientMap).toLinearMap := by
          intro x hx
          simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
            sub_eq_zero]
          exact heq_on x hx
        have hclosed : IsClosed
            (LinearMap.ker ((dualMap f).comp quotientMap - Λ.comp quotientMap).toLinearMap :
              Set L1Circle) :=
          isClosed_singleton.preimage ((dualMap f).comp quotientMap - Λ.comp quotientMap).continuous
        have htop : (Submodule.span ℂ (Set.range (fourierLp1 1))).topologicalClosure ≤
            LinearMap.ker ((dualMap f).comp quotientMap - Λ.comp quotientMap).toLinearMap :=
          Submodule.topologicalClosure_minimal _ hker hclosed
        rw [dense_span_fourierLp1] at htop
        exact htop trivial
      exact sub_eq_zero.mp hcl
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective H1Zero x
    exact congrArg (fun φ : L1Circle →L[ℂ] ℂ => φ g) hcomp
  exact ⟨f, hEq, hf_norm⟩

lemma norm_dualMap (f : HInfty) : ‖dualMap f‖ = ‖f‖ := by
  apply le_antisymm (norm_dualMap_le f)
  obtain ⟨f', hf', hnorm⟩ := dualMap_surjective_with_bound (dualMap f)
  have heq : f' = f := dualMap_injective hf'
  rwa [heq] at hnorm

/-- The isometric complex-linear equivalence `H∞ ≃ₗᵢ[ℂ] X*`. -/
noncomputable def dualIsometryHInfty : HInfty ≃ₗᵢ[ℂ] StrongDual ℂ HardyQuotient :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := dualMapLM
      norm_map' := norm_dualMap }
    (fun Λ => let ⟨f, hf, _⟩ := dualMap_surjective_with_bound Λ; ⟨f, hf⟩)

lemma dualIsometryHInfty_apply (f : HInfty) (g : L1Circle) :
    dualIsometryHInfty f (quotientMap g) =
      ∫ t : CircleT, (f : CircleT → ℂ) t * (g : CircleT → ℂ) t ∂circleMeasure := rfl

/-- D. `H¹₀` is closed in `L¹(𝕋)`, the pairing `⟨f, Q g⟩ = ∫ f g dm` identifies `X*`
isometrically with `H∞`, and `T₀(Q g) = (∫ g dm, ∫ z g dm)` is a well-defined bounded
operator `X → ℓ₂²(ℂ)`. -/
theorem dual_isometry_HInfty_and_explicitOpT0 :
    IsClosed (H1Zero : Set L1Circle) ∧
    (∃ Φ : HInfty ≃ₗᵢ[ℂ] StrongDual ℂ HardyQuotient,
      ∀ (f : HInfty) (g : L1Circle),
        Φ f (quotientMap g) =
          ∫ t : CircleT, (f : CircleT → ℂ) t * (g : CircleT → ℂ) t ∂circleMeasure) ∧
    (∃ T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2), IsExplicitOpT0 T₀) :=
  ⟨isClosed_H1Zero, ⟨dualIsometryHInfty, dualIsometryHInfty_apply⟩,
    ⟨explicitOpT0, isExplicitOpT0_explicitOpT0⟩⟩

end ComplexHardyQuotient
