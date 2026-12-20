/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ComplexHardyQuotient.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

/-!
# Fejér Kernel, Cesàro Means, and Basic Geometry of `X = L¹(𝕋)/H¹₀`

Self-contained harmonic analysis on `𝕋 = AddCircle (1 : ℝ)`:
- boundedness of Fourier coefficients on `L¹(𝕋)` and closedness of `H¹₀`,
- the explicit functionals `funcA (Q g) = ∫ g`, `funcB (Q g) = ∫ z g`, vectors `vecU`, `vecV`,
  and explicit rank-two operator `explicitOpT0`,
- the Fejér kernel `fejerKernel N` (`≥ 0`, integral `1`), Cesàro means `fejerMean N`,
  `L¹` contraction and `L¹` convergence `fejerMean N g → g`, Fourier uniqueness in `L¹(𝕋)`,
  and approximation of `H¹₀` by trigonometric polynomials supported on strictly positive
  Fourier frequencies.
-/

@[expose] public section

namespace ComplexHardyQuotient

open MeasureTheory AddCircle Filter Topology

/-! ### Basic `fourier` helpers -/

lemma fourier_one_mul (m n : ℤ) (t : CircleT) :
    fourier (T := (1 : ℝ)) m t * fourier (T := (1 : ℝ)) n t =
      fourier (T := (1 : ℝ)) (m + n) t := by
  rw [fourier_add]

lemma fourier_one_zero (t : CircleT) :
    fourier (T := (1 : ℝ)) 0 t = 1 := by
  simp [fourier_apply]

lemma fourier_one_neg (n : ℤ) (t : CircleT) :
    fourier (T := (1 : ℝ)) (-n) t = star (fourier (T := (1 : ℝ)) n t) := by
  simp [fourier_apply]

lemma norm_fourier_one (n : ℤ) (t : CircleT) :
    ‖fourier (T := (1 : ℝ)) n t‖ = 1 := by
  simp

lemma fourier_one_sub (n : ℤ) (t s : CircleT) :
    fourier (T := (1 : ℝ)) n (t - s) =
      fourier (T := (1 : ℝ)) n t * fourier (T := (1 : ℝ)) (-n) s := by
  have h : (n • (t - s) : CircleT) = n • t + (-n) • s := by
    rw [sub_eq_add_neg, smul_add, smul_neg, ← neg_smul]
  rw [fourier_apply, fourier_apply, fourier_apply, h, AddCircle.toCircle_add]
  rfl

/-- The `n`-th Fourier character `e_n(t) = e^{2πint}` as an element of `Lᵖ(𝕋, m)`. -/
noncomputable abbrev fourierLp1 (p : ENNReal) [Fact (1 ≤ p)] (n : ℤ) : Lp ℂ p circleMeasure :=
  _root_.fourierLp (T := (1 : ℝ)) p n

lemma fourierLp1_coeFn (p : ENNReal) [Fact (1 ≤ p)] (n : ℤ) :
    (fourierLp1 p n : CircleT → ℂ) =ᵐ[circleMeasure] fourier (T := (1 : ℝ)) n :=
  _root_.coeFn_fourierLp (T := (1 : ℝ)) p n

lemma norm_fourierLp1 (p : ENNReal) [Fact (1 ≤ p)] (n : ℤ) :
    ‖fourierLp1 p n‖ = 1 := by
  rw [Lp.norm_def]
  have h1 : eLpNorm (fourierLp1 p n : CircleT → ℂ) p circleMeasure =
      eLpNorm (fun _ : CircleT => (1 : ℝ)) p circleMeasure := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) aestronglyMeasurable_const ?_
    filter_upwards [fourierLp1_coeFn p n] with t ht
    rw [ht, norm_fourier_one, norm_one]
  rw [h1, eLpNorm_const (1 : ℝ) (ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out))
    (IsProbabilityMeasure.ne_zero circleMeasure)]
  simp

lemma fourierCoeff_fourier_one (m n : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (fourier (T := (1 : ℝ)) m) n = if m = n then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) m) n
  rw [h, Pi.single_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Ne.symm hmn]

lemma fourierCoeff_fourierLp1 (p : ENNReal) [Fact (1 ≤ p)] (m n : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (fourierLp1 p m : CircleT → ℂ) n = if m = n then 1 else 0 := by
  rw [congrFun (fourierCoeff_congr_ae (fourierLp1_coeFn p m)) n]
  exact fourierCoeff_fourier_one m n

lemma fourierLp1_mem_H1Zero {n : ℤ} (hn : 0 < n) :
    fourierLp1 1 n ∈ H1Zero := by
  intro k hk
  rw [fourierCoeff_fourierLp1]
  have hne : n ≠ k := by omega
  simp [hne]

lemma fourierLp1_mem_HInfty {n : ℤ} (hn : 0 ≤ n) :
    fourierLp1 ⊤ n ∈ HInfty := by
  intro k hk
  rw [fourierCoeff_fourierLp1]
  have hne : n ≠ k := by omega
  simp [hne]

/-! ### Bounded Fourier coefficient functionals and closedness of `H¹₀` -/

lemma norm_fourierCoeff_le_L1 (g : L1Circle) (n : ℤ) :
    ‖fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) n‖ ≤ ‖g‖ := by
  rw [fourierCoeff]
  calc ‖∫ t : CircleT, fourier (T := (1 : ℝ)) (-n) t • (g : CircleT → ℂ) t ∂circleMeasure‖
      ≤ ∫ t : CircleT, ‖fourier (T := (1 : ℝ)) (-n) t • (g : CircleT → ℂ) t‖ ∂circleMeasure :=
        norm_integral_le_integral_norm _
    _ = ∫ t : CircleT, ‖(g : CircleT → ℂ) t‖ ∂circleMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_smul, norm_fourier_one, one_mul]
    _ = ‖g‖ := (L1.norm_eq_integral_norm g).symm

/-- The `n`-th Fourier coefficient as a continuous linear functional on `L¹(𝕋)`. -/
noncomputable def fourierCoeffCLM (n : ℤ) : L1Circle →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) n
      map_add' := fun f g => by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f g)) n]
        simp only [fourierCoeff, Pi.add_apply, smul_add]
        exact integral_add
          (((Lp.memLp f).integrable le_rfl).bdd_mul
            (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
            (Eventually.of_forall fun t => by rw [norm_fourier_one]))
          (((Lp.memLp g).integrable le_rfl).bdd_mul
            (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
            (Eventually.of_forall fun t => by rw [norm_fourier_one]))
      map_smul' := fun c f => by
        rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c f)) n]
        simp only [fourierCoeff, Pi.smul_apply, RingHom.id_apply]
        have h : (fun t => fourier (T := (1 : ℝ)) (-n) t • (c • (f : CircleT → ℂ) t)) =
            fun t => c • (fourier (T := (1 : ℝ)) (-n) t • (f : CircleT → ℂ) t) := by
          ext t; exact smul_comm _ _ _
        rw [h, integral_smul] }
    1
    (fun g => by simpa [one_mul] using norm_fourierCoeff_le_L1 g n)

lemma fourierCoeffCLM_apply (n : ℤ) (g : L1Circle) :
    fourierCoeffCLM n g = fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) n := rfl

lemma norm_fourierCoeffCLM_le (n : ℤ) : ‖fourierCoeffCLM n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `H¹₀` is closed in `L¹(𝕋)`. -/
theorem isClosed_H1Zero : IsClosed (H1Zero : Set L1Circle) := by
  have hEq : (H1Zero : Set L1Circle) =
      ⋂ (n : ℤ) (_ : n ≤ 0), (fourierCoeffCLM n) ⁻¹' {(0 : ℂ)} := by
    ext g
    simp [H1Zero, fourierSubmodule, fourierCoeffCLM_apply]
  rw [hEq]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (fourierCoeffCLM n).continuous

/-- `HardyQuotient` is a `NormedAddCommGroup` (extending its canonical seminorm). -/
@[instance_reducible]
noncomputable def hardyQuotientNormedAddCommGroup : NormedAddCommGroup HardyQuotient :=
  @Submodule.Quotient.normedAddCommGroup _ _ _ _ _ H1Zero isClosed_H1Zero

/-- `HardyQuotient` is complete. -/
lemma hardyQuotientCompleteSpace : CompleteSpace HardyQuotient :=
  inferInstance

/-! ### Bounded quotient functionals `funcA`, `funcB`, vectors `vecU`, `vecV`, and `explicitOpT0` -/

/-- Lift a bounded linear functional on `L¹(𝕋)` vanishing on `H¹₀` to `X = L¹(𝕋)/H¹₀`. -/
noncomputable def liftToQuotient (φ : L1Circle →L[ℂ] ℂ)
    (hvan : ∀ h ∈ H1Zero, φ h = 0) : HardyQuotient →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (H1Zero.liftQ φ.toLinearMap fun h hh => by simpa using hvan h hh)
    ‖φ‖
    (fun x => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      by_cases hφ0 : ‖φ‖ = 0
      · obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective H1Zero x
        have h0 : φ g = 0 := by
          have := φ.le_opNorm g
          rw [hφ0, zero_mul] at this
          exact norm_le_zero_iff.mp this
        change ‖φ g‖ ≤ ‖φ‖ * _ + ε
        simp [h0, hφ0, hε.le]
      · have hφpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
        obtain ⟨g, rfl, hg⟩ := Submodule.Quotient.norm_mk_lt x (div_pos hε hφpos)
        calc ‖(H1Zero.liftQ φ.toLinearMap _) (Submodule.Quotient.mk g)‖
            = ‖φ g‖ := rfl
          _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
          _ ≤ ‖φ‖ * (‖(Submodule.Quotient.mk g : HardyQuotient)‖ + ε / ‖φ‖) :=
              mul_le_mul_of_nonneg_left hg.le hφpos.le
          _ = ‖φ‖ * ‖(Submodule.Quotient.mk g : HardyQuotient)‖ + ε := by
              rw [mul_add, mul_div_cancel₀ _ hφ0])

lemma liftToQuotient_quotientMap (φ : L1Circle →L[ℂ] ℂ)
    (hvan : ∀ h ∈ H1Zero, φ h = 0) (g : L1Circle) :
    liftToQuotient φ hvan (quotientMap g) = φ g := rfl

lemma norm_liftToQuotient_le (φ : L1Circle →L[ℂ] ℂ)
    (hvan : ∀ h ∈ H1Zero, φ h = 0) :
    ‖liftToQuotient φ hvan‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

/-- The bounded functional `a(Q g) = ∫ g dm = ĝ(0)` on `X`. -/
noncomputable def funcA : HardyQuotient →L[ℂ] ℂ :=
  liftToQuotient (fourierCoeffCLM 0) fun _ hh => hh 0 le_rfl

/-- The bounded functional `b(Q g) = ∫ z g dm = ĝ(-1)` on `X`. -/
noncomputable def funcB : HardyQuotient →L[ℂ] ℂ :=
  liftToQuotient (fourierCoeffCLM (-1)) fun _ hh => hh (-1) (by omega)

lemma funcA_quotientMap (g : L1Circle) :
    funcA (quotientMap g) = ∫ t : CircleT, (g : CircleT → ℂ) t ∂circleMeasure := by
  change fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) 0 = _
  simp [fourierCoeff]

lemma funcB_quotientMap (g : L1Circle) :
    funcB (quotientMap g) =
      ∫ t : CircleT, fourier (T := (1 : ℝ)) 1 t * (g : CircleT → ℂ) t ∂circleMeasure := by
  change fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) (-1) = _
  simp [fourierCoeff, smul_eq_mul]

lemma norm_funcA_le : ‖funcA‖ ≤ 1 :=
  (norm_liftToQuotient_le _ _).trans (norm_fourierCoeffCLM_le 0)

lemma norm_funcB_le : ‖funcB‖ ≤ 1 :=
  (norm_liftToQuotient_le _ _).trans (norm_fourierCoeffCLM_le (-1))

/-- The unit vector `u = Q(1) ∈ X`. -/
noncomputable def vecU : HardyQuotient := quotientMap (fourierLp1 1 0)

/-- The unit vector `v = Q(z̄) ∈ X`. -/
noncomputable def vecV : HardyQuotient := quotientMap (fourierLp1 1 (-1))

lemma funcA_vecU : funcA vecU = 1 := by
  change fourierCoeff (T := (1 : ℝ)) (fourierLp1 1 0 : CircleT → ℂ) 0 = 1
  rw [fourierCoeff_fourierLp1]; simp

lemma funcB_vecU : funcB vecU = 0 := by
  change fourierCoeff (T := (1 : ℝ)) (fourierLp1 1 0 : CircleT → ℂ) (-1) = 0
  rw [fourierCoeff_fourierLp1]; simp

lemma funcA_vecV : funcA vecV = 0 := by
  change fourierCoeff (T := (1 : ℝ)) (fourierLp1 1 (-1) : CircleT → ℂ) 0 = 0
  rw [fourierCoeff_fourierLp1]; simp

lemma funcB_vecV : funcB vecV = 1 := by
  change fourierCoeff (T := (1 : ℝ)) (fourierLp1 1 (-1) : CircleT → ℂ) (-1) = 1
  rw [fourierCoeff_fourierLp1]; simp

lemma norm_vecU : ‖vecU‖ = 1 := by
  apply le_antisymm
  · calc ‖vecU‖ ≤ ‖fourierLp1 1 0‖ := Submodule.Quotient.norm_mk_le H1Zero _
      _ = 1 := norm_fourierLp1 1 0
  · calc (1 : ℝ) = ‖funcA vecU‖ := by rw [funcA_vecU, norm_one]
      _ ≤ ‖funcA‖ * ‖vecU‖ := funcA.le_opNorm vecU
      _ ≤ 1 * ‖vecU‖ := mul_le_mul_of_nonneg_right norm_funcA_le (norm_nonneg _)
      _ = ‖vecU‖ := one_mul _

lemma norm_vecV : ‖vecV‖ = 1 := by
  apply le_antisymm
  · calc ‖vecV‖ ≤ ‖fourierLp1 1 (-1)‖ := Submodule.Quotient.norm_mk_le H1Zero _
      _ = 1 := norm_fourierLp1 1 (-1)
  · calc (1 : ℝ) = ‖funcB vecV‖ := by rw [funcB_vecV, norm_one]
      _ ≤ ‖funcB‖ * ‖vecV‖ := funcB.le_opNorm vecV
      _ ≤ 1 * ‖vecV‖ := mul_le_mul_of_nonneg_right norm_funcB_le (norm_nonneg _)
      _ = ‖vecV‖ := one_mul _

lemma vecU_ne_zero : vecU ≠ 0 := by
  intro h
  have h1 := funcA_vecU
  rw [h, map_zero] at h1
  exact zero_ne_one h1

lemma hardyQuotientNontrivial : Nontrivial HardyQuotient :=
  ⟨⟨vecU, 0, vecU_ne_zero⟩⟩

lemma norm_funcA : ‖funcA‖ = 1 := by
  apply le_antisymm norm_funcA_le
  calc (1 : ℝ) = ‖funcA vecU‖ := by rw [funcA_vecU, norm_one]
    _ ≤ ‖funcA‖ * ‖vecU‖ := funcA.le_opNorm vecU
    _ = ‖funcA‖ := by rw [norm_vecU, mul_one]

lemma norm_funcB : ‖funcB‖ = 1 := by
  apply le_antisymm norm_funcB_le
  calc (1 : ℝ) = ‖funcB vecV‖ := by rw [funcB_vecV, norm_one]
    _ ≤ ‖funcB‖ * ‖vecV‖ := funcB.le_opNorm vecV
    _ = ‖funcB‖ := by rw [norm_vecV, mul_one]

/-- The explicit rank-two operator `T₀ : X → ℓ₂²(ℂ)`, `T₀ x = (a(x), b(x))`. -/
noncomputable def explicitOpT0 : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 ![funcA x, funcB x]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
    (Real.sqrt 2)
    (fun x => by
      have hsq : ‖WithLp.toLp 2 ![funcA x, funcB x]‖ ^ 2 = ‖funcA x‖ ^ 2 + ‖funcB x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      have ha : ‖funcA x‖ ≤ ‖x‖ := (funcA.le_opNorm x).trans
        (by rw [norm_funcA, one_mul])
      have hb : ‖funcB x‖ ≤ ‖x‖ := (funcB.le_opNorm x).trans
        (by rw [norm_funcB, one_mul])
      have hle : ‖WithLp.toLp 2 ![funcA x, funcB x]‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
        rw [hsq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [norm_nonneg (funcA x), norm_nonneg (funcB x), norm_nonneg x]
      exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)))

lemma isExplicitOpT0_explicitOpT0 : IsExplicitOpT0 explicitOpT0 := by
  intro g
  ext i
  fin_cases i
  · exact funcA_quotientMap g
  · exact funcB_quotientMap g

lemma eq_explicitOpT0_of_isExplicitOpT0
    {T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)} (hT₀ : IsExplicitOpT0 T₀) :
    T₀ = explicitOpT0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective H1Zero x
  change T₀ (quotientMap g) = explicitOpT0 (quotientMap g)
  rw [hT₀ g, isExplicitOpT0_explicitOpT0 g]

/-! ### Fejér kernel and Cesàro means -/

/-- The Fejér weight `1 - |k|/N` for `|k| < N`, and `0` otherwise. -/
noncomputable def fejerWeight (N : ℕ) (k : ℤ) : ℂ :=
  if k.natAbs < N then Complex.ofReal (((N - k.natAbs : ℕ) : ℝ) / (N : ℝ)) else 0

/-- The `N`-th Fejér kernel `K_N(t) = ∑_{|k|<N} (1 - |k|/N) e_k(t)` as a continuous function. -/
noncomputable def fejerKernel (N : ℕ) : C(CircleT, ℂ) :=
  ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), fejerWeight N k • fourier (T := (1 : ℝ)) k

lemma fejerKernel_apply (N : ℕ) (t : CircleT) :
    fejerKernel N t =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), fejerWeight N k * fourier (T := (1 : ℝ)) k t := by
  simp [fejerKernel]

/-- Exact algebraic identity `K_N(t) = (1/N) ‖∑_{j<N} e_j(t)‖²` for `N ≥ 1`. -/
lemma fejerKernel_eq_norm_sq {N : ℕ} (_hN : 0 < N) (t : CircleT) :
    fejerKernel N t =
      (((‖∑ j ∈ Finset.range N, fourier (T := (1 : ℝ)) (j : ℤ) t‖ ^ 2 / (N : ℝ)) : ℝ) : ℂ) := by
  have hsq : (((‖∑ j ∈ Finset.range N, fourier (T := (1 : ℝ)) (j : ℤ) t‖ ^ 2 : ℝ) : ℂ)) =
      (∑ j ∈ Finset.range N, fourier (T := (1 : ℝ)) (j : ℤ) t) *
        star (∑ l ∈ Finset.range N, fourier (T := (1 : ℝ)) (l : ℤ) t) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  rw [Complex.ofReal_div, hsq, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← fourier_one_neg, fourier_one_mul]
  rw [← Finset.sum_product']
  have hfiber :
      ∑ x ∈ Finset.range N ×ˢ Finset.range N, fourier (T := (1 : ℝ)) ((x.1 : ℤ) + -(x.2 : ℤ)) t =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ((N - k.natAbs : ℕ) : ℂ) * fourier (T := (1 : ℝ)) k t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => (x.1 : ℤ) - (x.2 : ℤ))
      (t := Finset.Ioo (-(N : ℤ)) (N : ℤ))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hcard :
          ((Finset.range N ×ˢ Finset.range N).filter fun x => (x.1 : ℤ) - (x.2 : ℤ) = k).card =
            N - k.natAbs := by
        by_cases hk0 : 0 ≤ k
        · lift k to ℕ using hk0
          simp only [Int.natAbs_natCast]
          have hbij :
              ((Finset.range N ×ˢ Finset.range N).filter fun x => (x.1 : ℤ) - (x.2 : ℤ) = (k : ℤ)).card =
                (Finset.range (N - k)).card := by
            refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
              omega
            · intro x₁ hx₁ x₂ hx₂ h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
              ext <;> omega
            · intro l hl
              simp only [Finset.mem_range] at hl
              refine ⟨(l + k, l), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
          rw [hbij, Finset.card_range]
        · push Not at hk0
          obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
          subst hm
          simp only [Int.natAbs_neg, Int.natAbs_natCast]
          have hbij :
              ((Finset.range N ×ˢ Finset.range N).filter fun x => (x.1 : ℤ) - (x.2 : ℤ) = -(m : ℤ)).card =
                (Finset.range (N - m)).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
              omega
            · intro x₁ hx₁ x₂ hx₂ h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
              ext <;> omega
            · intro j hj
              simp only [Finset.mem_range] at hj
              refine ⟨(j, j + m), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
          rw [hbij, Finset.card_range]
      have hconst :
          ∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter fun x => (x.1 : ℤ) - (x.2 : ℤ) = k,
            fourier (T := (1 : ℝ)) ((x.1 : ℤ) + -(x.2 : ℤ)) t =
          ∑ _x ∈ (Finset.range N ×ˢ Finset.range N).filter fun x => (x.1 : ℤ) - (x.2 : ℤ) = k,
            fourier (T := (1 : ℝ)) k t := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        rw [← sub_eq_add_neg, hx.2]
      rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hx ⊢
      omega
  rw [hfiber, fejerKernel_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ioo] at hk
  have hklt : k.natAbs < N := by omega
  simp [fejerWeight, hklt, mul_div_right_comm]

lemma fejerKernel_nonneg {N : ℕ} (hN : 0 < N) (t : CircleT) :
    0 ≤ (fejerKernel N t).re ∧ (fejerKernel N t).im = 0 := by
  rw [fejerKernel_eq_norm_sq hN t, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_nonneg (sq_nonneg _) (Nat.cast_nonneg N), rfl⟩

lemma norm_fejerKernel_eq_re {N : ℕ} (hN : 0 < N) (t : CircleT) :
    ‖fejerKernel N t‖ = (fejerKernel N t).re := by
  rw [fejerKernel_eq_norm_sq hN t, Complex.norm_real, Complex.ofReal_re,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg N))]

lemma integral_fejerKernel {N : ℕ} (hN : 0 < N) :
    ∫ t : CircleT, fejerKernel N t ∂circleMeasure = 1 := by
  have h1 : (∫ t : CircleT, fejerKernel N t ∂circleMeasure) =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        fejerWeight N k * ∫ t : CircleT, fourier (T := (1 : ℝ)) k t ∂circleMeasure := by
    simp_rw [fejerKernel_apply]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    · intro k _
      exact ((fourier (T := (1 : ℝ)) k).continuous.const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [h1]
  have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Ioo]; omega
  rw [Finset.sum_eq_single (0 : ℤ)]
  · have hN0 : N ≠ 0 := by omega
    simp [fejerWeight, hN, hN0]
  · intro k _ hk0
    have hint : ∫ t : CircleT, fourier (T := (1 : ℝ)) k t ∂circleMeasure = 0 := by
      have := fourierCoeff_fourier_one k 0
      simp only [fourierCoeff, neg_zero, fourier_one_zero, one_smul, hk0, ↓reduceIte] at this
      exact this
    rw [hint, mul_zero]
  · intro h; exact absurd h0mem h

lemma integral_norm_fejerKernel {N : ℕ} (hN : 0 < N) :
    ∫ t : CircleT, ‖fejerKernel N t‖ ∂circleMeasure = 1 := by
  have hre : ∀ t, ‖fejerKernel N t‖ = (fejerKernel N t).re := norm_fejerKernel_eq_re hN
  simp_rw [hre]
  have hcont : Integrable (fun t => fejerKernel N t) circleMeasure :=
    (fejerKernel N).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have := Complex.reCLM.integral_comp_comm hcont
  simpa [integral_fejerKernel hN] using this

/-- The `N`-th Fejér (Cesàro) mean `σ_N g` of `g ∈ L¹(𝕋)` as a continuous function on `𝕋`. -/
noncomputable def fejerMean (N : ℕ) (g : L1Circle) : C(CircleT, ℂ) :=
  ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
    (fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) k) •
      fourier (T := (1 : ℝ)) k

/-- The `N`-th Fejér mean embedded in `L¹(𝕋)`. -/
noncomputable def fejerMeanLp (N : ℕ) (g : L1Circle) : L1Circle :=
  ContinuousMap.toLp 1 circleMeasure ℂ (fejerMean N g)

lemma fejerMean_apply (N : ℕ) (g : L1Circle) (t : CircleT) :
    fejerMean N g t =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) k *
          fourier (T := (1 : ℝ)) k t := by
  simp [fejerMean, mul_assoc]

lemma fejerMean_eq_integral (N : ℕ) (g : L1Circle) (t : CircleT) :
    fejerMean N g t =
      ∫ s : CircleT, fejerKernel N (t - s) * (g : CircleT → ℂ) s ∂circleMeasure := by
  rw [fejerMean_apply]
  have hsum : ∀ s : CircleT,
      fejerKernel N (t - s) * (g : CircleT → ℂ) s =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (fejerWeight N k * fourier (T := (1 : ℝ)) k t) *
            (fourier (T := (1 : ℝ)) (-k) s * (g : CircleT → ℂ) s) := by
    intro s
    rw [fejerKernel_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fourier_one_sub]
    ring
  simp_rw [hsum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    simp only [fourierCoeff, smul_eq_mul]
    ring
  · intro k _
    refine Integrable.const_mul ?_ _
    exact ((Lp.memLp g).integrable le_rfl).bdd_mul
      (fourier (T := (1 : ℝ)) (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [norm_fourier_one])

lemma norm_fejerMeanLp_le {N : ℕ} (hN : 0 < N) (g : L1Circle) :
    ‖fejerMeanLp N g‖ ≤ ‖g‖ := by
  rw [L1.norm_eq_integral_norm]
  have h1 : ∫ t : CircleT, ‖(fejerMeanLp N g : CircleT → ℂ) t‖ ∂circleMeasure =
      ∫ t : CircleT, ‖fejerMean N g t‖ ∂circleMeasure :=
    integral_congr_ae (by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) circleMeasure (fejerMean N g)] with t ht
      dsimp only [fejerMeanLp]
      rw [ht])
  rw [h1]
  have h2 : ∀ t : CircleT,
      ‖fejerMean N g t‖ ≤
        ∫ s : CircleT, ‖fejerKernel N (t - s)‖ * ‖(g : CircleT → ℂ) s‖ ∂circleMeasure := by
    intro t
    rw [fejerMean_eq_integral]
    calc ‖∫ s : CircleT, fejerKernel N (t - s) * (g : CircleT → ℂ) s ∂circleMeasure‖
        ≤ ∫ s : CircleT, ‖fejerKernel N (t - s) * (g : CircleT → ℂ) s‖ ∂circleMeasure :=
          norm_integral_le_integral_norm _
      _ = ∫ s : CircleT, ‖fejerKernel N (t - s)‖ * ‖(g : CircleT → ℂ) s‖ ∂circleMeasure := by
          simp_rw [norm_mul]
  have hM : ∃ M : ℝ, ∀ u : CircleT, ‖fejerKernel N u‖ ≤ M :=
    ⟨‖fejerKernel N‖, fun u => ContinuousMap.norm_coe_le_norm (fejerKernel N) u⟩
  obtain ⟨M, hM⟩ := hM
  have hint_prod : Integrable
      (Function.uncurry fun t s : CircleT => ‖fejerKernel N (t - s)‖ * ‖(g : CircleT → ℂ) s‖)
      (circleMeasure.prod circleMeasure) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun t s : CircleT => ‖fejerKernel N (t - s)‖ * ‖(g : CircleT → ℂ) s‖)
        (circleMeasure.prod circleMeasure) := by
      have hK : Continuous fun p : CircleT × CircleT => ‖fejerKernel N (p.1 - p.2)‖ :=
        (fejerKernel N).continuous.norm.comp (continuous_fst.sub continuous_snd)
      have hg : AEStronglyMeasurable (fun p : CircleT × CircleT => ‖(g : CircleT → ℂ) p.2‖)
          (circleMeasure.prod circleMeasure) :=
        (Lp.aestronglyMeasurable g).norm.comp_snd
      exact hK.aestronglyMeasurable.mul hg
    have hdom : Integrable (fun p : CircleT × CircleT => M * ‖(g : CircleT → ℂ) p.2‖)
        (circleMeasure.prod circleMeasure) := by
      have h1 : Integrable (fun _ : CircleT => (1 : ℝ)) circleMeasure := integrable_const 1
      have h2 : Integrable (fun s : CircleT => M * ‖(g : CircleT → ℂ) s‖) circleMeasure :=
        ((Lp.memLp g).integrable le_rfl).norm.const_mul M
      simpa using h1.mul_prod h2
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hint_rhs : Integrable
      (fun t : CircleT => ∫ s : CircleT, ‖fejerKernel N (t - s)‖ * ‖(g : CircleT → ℂ) s‖ ∂circleMeasure)
      circleMeasure := hint_prod.integral_prod_left
  calc ∫ t : CircleT, ‖fejerMean N g t‖ ∂circleMeasure
      ≤ ∫ t : CircleT, ∫ s : CircleT, ‖fejerKernel N (t - s)‖ * ‖(g : CircleT → ℂ) s‖
          ∂circleMeasure ∂circleMeasure :=
        integral_mono ((fejerMean N g).continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) hint_rhs h2
    _ = ∫ s : CircleT, ∫ t : CircleT, ‖fejerKernel N (t - s)‖ * ‖(g : CircleT → ℂ) s‖
          ∂circleMeasure ∂circleMeasure :=
        integral_integral_swap hint_prod
    _ = ∫ s : CircleT, (∫ t : CircleT, ‖fejerKernel N (t - s)‖ ∂circleMeasure) *
          ‖(g : CircleT → ℂ) s‖ ∂circleMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        exact integral_mul_const _ _
    _ = ∫ s : CircleT, 1 * ‖(g : CircleT → ℂ) s‖ ∂circleMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [integral_sub_right_eq_self (fun t => ‖fejerKernel N t‖) s,
          integral_norm_fejerKernel hN]
    _ = ‖g‖ := by
        simp_rw [one_mul]
        exact (L1.norm_eq_integral_norm g).symm

lemma fejerMeanLp_add (N : ℕ) (f g : L1Circle) :
    fejerMeanLp N (f + g) = fejerMeanLp N f + fejerMeanLp N g := by
  have h : fejerMean N (f + g) = fejerMean N f + fejerMean N g := by
    ext t
    simp only [fejerMean_apply, ContinuousMap.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : fourierCoeff (T := (1 : ℝ)) ((f + g : L1Circle) : CircleT → ℂ) k =
        fourierCoeff (T := (1 : ℝ)) (f : CircleT → ℂ) k +
        fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) k :=
      map_add (fourierCoeffCLM k) f g
    rw [hc]; ring
  simp only [fejerMeanLp, h, map_add]

lemma fejerMeanLp_sub (N : ℕ) (f g : L1Circle) :
    fejerMeanLp N (f - g) = fejerMeanLp N f - fejerMeanLp N g := by
  have h := fejerMeanLp_add N (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma fejerMeanLp_smul (N : ℕ) (c : ℂ) (f : L1Circle) :
    fejerMeanLp N (c • f) = c • fejerMeanLp N f := by
  have h : fejerMean N (c • f) = c • fejerMean N f := by
    ext t
    simp only [fejerMean_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : fourierCoeff (T := (1 : ℝ)) ((c • f : L1Circle) : CircleT → ℂ) k =
        c * fourierCoeff (T := (1 : ℝ)) (f : CircleT → ℂ) k :=
      map_smul (fourierCoeffCLM k) c f
    rw [hc]; ring
  simp only [fejerMeanLp, h, map_smul]

lemma fejerMean_fourierLp1 (N : ℕ) (m : ℤ) :
    fejerMean N (fourierLp1 1 m) = fejerWeight N m • fourier (T := (1 : ℝ)) m := by
  ext t
  rw [fejerMean_apply, ContinuousMap.smul_apply, smul_eq_mul]
  by_cases hm : m ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ)
  · rw [Finset.sum_eq_single m]
    · rw [fourierCoeff_fourierLp1]; simp
    · intro k _ hkm
      rw [fourierCoeff_fourierLp1]; simp [Ne.symm hkm]
    · intro h; exact absurd hm h
  · have h0 : fejerWeight N m = 0 := by
      simp only [Finset.mem_Ioo] at hm
      have hge : ¬ m.natAbs < N := by omega
      simp [fejerWeight, hge]
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : m ≠ k := fun h => hm (h ▸ hk)
    rw [fourierCoeff_fourierLp1]; simp [hkm]

lemma tendsto_fejerWeight (m : ℤ) :
    Tendsto (fun N : ℕ => fejerWeight N m) atTop (𝓝 (1 : ℂ)) := by
  have hdiv : Tendsto (fun N : ℕ => (m.natAbs : ℝ) / (N : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hreal : Tendsto (fun N : ℕ => (1 : ℝ) - (m.natAbs : ℝ) / (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hdiv
  have hcomplex : Tendsto (fun N : ℕ => Complex.ofReal ((1 : ℝ) - (m.natAbs : ℝ) / (N : ℝ)))
      atTop (𝓝 (1 : ℂ)) := by
    have h1 : Complex.ofReal (1 : ℝ) = (1 : ℂ) := Complex.ofReal_one
    rw [← h1]
    exact (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hreal
  refine hcomplex.congr' ?_
  filter_upwards [eventually_gt_atTop m.natAbs] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [fejerWeight, hN, ↓reduceIte]
  congr 1
  rw [Nat.cast_sub hN.le, sub_div, div_self hN0]

lemma tendsto_fejerMeanLp_fourierLp1 (m : ℤ) :
    Tendsto (fun N : ℕ => fejerMeanLp N (fourierLp1 1 m)) atTop (𝓝 (fourierLp1 1 m)) := by
  have heq : (fun N => fejerMeanLp N (fourierLp1 1 m)) =
      fun N => fejerWeight N m • fourierLp1 1 m := by
    ext1 N
    rw [fejerMeanLp, fejerMean_fourierLp1, map_smul]
  rw [heq]
  simpa using (tendsto_fejerWeight m).smul_const (fourierLp1 1 m)

/-- Trigonometric polynomials are dense in `L¹(𝕋)`. -/
lemma dense_span_fourierLp1 :
    (Submodule.span ℂ (Set.range (fourierLp1 1))).topologicalClosure = ⊤ :=
  _root_.span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 1) (by norm_num)

/-- Fejér's theorem in `L¹(𝕋)`: `σ_N g → g` in `L¹(𝕋)` for every `g ∈ L¹(𝕋)`. -/
theorem tendsto_fejerMeanLp (g : L1Circle) :
    Tendsto (fun N : ℕ => fejerMeanLp N g) atTop (𝓝 g) := by
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range (fourierLp1 1)),
      Tendsto (fun N => fejerMeanLp N p) atTop (𝓝 p) := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨n, rfl⟩
      exact tendsto_fejerMeanLp_fourierLp1 n
    · have h0 : ∀ N, fejerMeanLp N 0 = 0 := fun N => by
        have := fejerMeanLp_smul N 0 0
        simpa using this
      simp_rw [h0]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      simp_rw [fejerMeanLp_add]
      exact hx.add hy
    · intro c x _ hx
      simp_rw [fejerMeanLp_smul]
      exact hx.const_smul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : g ∈ closure (Submodule.span ℂ (Set.range (fourierLp1 1)) : Set L1Circle) := by
    change g ∈ (Submodule.span ℂ (Set.range (fourierLp1 1))).topologicalClosure
    rw [dense_span_fourierLp1]; trivial
  obtain ⟨p, hp_mem, hp_dist⟩ :=
    Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan p hp_mem) (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 0 < N := by omega
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  calc dist (fejerMeanLp N g) g
      ≤ dist (fejerMeanLp N g) (fejerMeanLp N p) +
          dist (fejerMeanLp N p) p + dist p g := by
        linarith [dist_triangle (fejerMeanLp N g) (fejerMeanLp N p) g,
          dist_triangle (fejerMeanLp N p) p g]
    _ = ‖fejerMeanLp N (g - p)‖ + dist (fejerMeanLp N p) p + dist g p := by
        rw [dist_eq_norm, ← fejerMeanLp_sub, dist_comm p g]
    _ ≤ ‖g - p‖ + dist (fejerMeanLp N p) p + dist g p := by
        gcongr; exact norm_fejerMeanLp_le hN1 (g - p)
    _ = 2 * dist g p + dist (fejerMeanLp N p) p := by
        rw [dist_eq_norm g p]; ring
    _ < 2 * (ε / 3) + ε / 3 := by
        linarith [hp_dist, hN₀ N hN0]
    _ = ε := by ring

/-- Fourier uniqueness in `L¹(𝕋)`: if all Fourier coefficients of `g` vanish, then `g = 0`. -/
theorem eq_zero_of_fourierCoeff_eq_zero {g : L1Circle}
    (hg : ∀ n : ℤ, fourierCoeff (T := (1 : ℝ)) (g : CircleT → ℂ) n = 0) :
    g = 0 := by
  have hmean : ∀ N : ℕ, fejerMeanLp N g = 0 := fun N => by
    have h0 : fejerMean N g = 0 := by
      ext t
      simp [fejerMean_apply, hg]
    simp [fejerMeanLp, h0]
  have ht := tendsto_fejerMeanLp g
  simp_rw [hmean] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- For `h ∈ H¹₀`, the `N`-th Fejér mean lies in `H¹₀`. -/
lemma fejerMeanLp_mem_H1Zero {h : L1Circle} (hh : h ∈ H1Zero) (N : ℕ) :
    fejerMeanLp N h ∈ H1Zero := by
  let S : Finset ℤ := Finset.filter (fun k : ℤ => 0 < k) (Finset.Ioo (-(N : ℤ)) (N : ℤ))
  have hsum : fejerMeanLp N h =
      ∑ k ∈ S,
        (fejerWeight N k * fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) k) •
          fourierLp1 1 k := by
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
    rw [fejerMeanLp, hC, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
  rw [hsum]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (fourierLp1_mem_H1Zero (Finset.mem_filter.mp hk).2)

end ComplexHardyQuotient
