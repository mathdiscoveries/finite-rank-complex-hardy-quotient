/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false

/-!
# Complex Hardy Quotient `L¹(𝕋)/H¹₀`: Definitions

The core specification definitions matching `Challenge.lean`, placed in a standalone module
for the proof library.
-/

@[expose] public section

namespace ComplexHardyQuotient

open MeasureTheory AddCircle

/-- The unit circle `𝕋 = ℝ / ℤ` with period `1`. -/
abbrev CircleT : Type := AddCircle (1 : ℝ)

/-- Normalized Haar (Lebesgue) probability measure `m` on `𝕋`. -/
noncomputable abbrev circleMeasure : Measure CircleT := haarAddCircle

/-- Complex `L¹(𝕋, m)`. -/
abbrev L1Circle : Type := Lp ℂ 1 circleMeasure

/-- Complex `L∞(𝕋, m)`. -/
abbrev LInftyCircle : Type := Lp ℂ ⊤ circleMeasure

/-- Submodule of `Lᵖ(𝕋, m)` (`p ≥ 1`) whose Fourier coefficients vanish on `P : ℤ → Prop`. -/
noncomputable def fourierSubmodule (p : ENNReal) (hp : 1 ≤ p) (P : ℤ → Prop) :
    Submodule ℂ (Lp ℂ p circleMeasure) where
  carrier := {h | ∀ n : ℤ, P n → fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) n = 0}
  zero_mem' := fun n _ =>
    (congrFun (fourierCoeff_congr_ae (Lp.coeFn_zero ℂ p circleMeasure)) n).trans
      ((integral_congr_ae (Filter.Eventually.of_forall fun t =>
        smul_zero (fourier (T := (1 : ℝ)) (-n) t))).trans (integral_zero CircleT ℂ))
  add_mem' := fun {f g} hf hg n hn =>
    (congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f g)) n).trans
      ((integral_congr_ae (Filter.Eventually.of_forall fun t =>
        smul_add (fourier (T := (1 : ℝ)) (-n) t) (f t) (g t))).trans
        ((integral_add
            (((Lp.memLp f).integrable hp).bdd_mul
              (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun t =>
                (ContinuousMap.norm_coe_le_norm (fourier (T := (1 : ℝ)) (-n)) t).trans_eq
                  (fourier_norm (-n))))
            (((Lp.memLp g).integrable hp).bdd_mul
              (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun t =>
                (ContinuousMap.norm_coe_le_norm (fourier (T := (1 : ℝ)) (-n)) t).trans_eq
                  (fourier_norm (-n))))).trans
          ((congrArg₂ (· + ·) (hf n hn) (hg n hn)).trans (add_zero 0))))
  smul_mem' := fun c {f} hf n hn =>
    (congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c f)) n).trans
      ((integral_congr_ae (Filter.Eventually.of_forall fun t =>
        smul_comm (fourier (T := (1 : ℝ)) (-n) t) c (f t))).trans
        ((integral_smul c fun t => fourier (T := (1 : ℝ)) (-n) t • f t).trans
          ((congrArg (c • ·) (hf n hn)).trans (smul_zero c))))

/-- The Hardy subspace `H¹₀ = {h ∈ L¹(𝕋) : ĥ(n) = 0 for all n ≤ 0}`. -/
noncomputable def H1Zero : Submodule ℂ L1Circle :=
  fourierSubmodule 1 le_rfl (· ≤ 0)

/-- The Hardy space `H∞ = {f ∈ L∞(𝕋) : f̂(n) = 0 for all n < 0}`. -/
noncomputable def HInfty : Submodule ℂ LInftyCircle :=
  fourierSubmodule ⊤ le_top (· < 0)

/-- The complex quotient space `X = L¹(𝕋) / H¹₀`. -/
abbrev HardyQuotient : Type := L1Circle ⧸ H1Zero

/-- The bounded quotient map `Q : L¹(𝕋) → X`. -/
noncomputable def quotientMap : L1Circle →L[ℂ] HardyQuotient :=
  H1Zero.mkQ.mkContinuous 1 fun x =>
    (Submodule.Quotient.norm_mk_le H1Zero x).trans_eq (one_mul ‖x‖).symm

/-- A bounded complex-linear operator `T : E → F` attains its norm if `‖T x‖ = ‖T‖` for some
unit vector `x ∈ E` (`‖x‖ = 1`). -/
def AttainsNorm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) : Prop :=
  ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖

/-- The set `NA(E, F)` of norm-attaining bounded complex-linear operators from `E` to `F`. -/
def NA (E F : Type*) [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] : Set (E →L[ℂ] F) :=
  {T | AttainsNorm T}

/-- Lindenstrauss's property B for complex Banach spaces: `NA(Y, F)` is norm-dense in
`L(Y, F)` for every nontrivial complex Banach space `Y`. -/
def HasPropertyB (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] [Nontrivial Y],
    Dense (NA Y F)

/-- Characterizing predicate for the explicit rank-two operator
`T₀ : X → ℓ₂²(ℂ)`, `T₀(Q g) = (∫ g dm, ∫ z g dm)`. -/
def IsExplicitOpT0 (T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ g : L1Circle, T₀ (quotientMap g) =
    WithLp.toLp 2 ![∫ t : CircleT, (g : CircleT → ℂ) t ∂circleMeasure,
      ∫ t : CircleT, fourier (T := (1 : ℝ)) 1 t * (g : CircleT → ℂ) t ∂circleMeasure]

end ComplexHardyQuotient
