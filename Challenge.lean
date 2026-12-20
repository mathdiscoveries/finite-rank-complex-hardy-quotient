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
@[expose] public section
namespace ComplexHardyQuotient
open MeasureTheory AddCircle

abbrev CircleT : Type := AddCircle (1 : ℝ)
noncomputable abbrev circleMeasure : Measure CircleT := haarAddCircle
abbrev L1Circle : Type := Lp ℂ 1 circleMeasure
abbrev LInftyCircle : Type := Lp ℂ ⊤ circleMeasure
noncomputable def fourierSubmodule (p : ENNReal) (hp : 1 ≤ p) (P : ℤ → Prop) : Submodule ℂ (Lp ℂ p circleMeasure) where
  carrier := {h | ∀ n : ℤ, P n → fourierCoeff (T := (1 : ℝ)) (h : CircleT → ℂ) n = 0}
  zero_mem' := fun n _ => (congrFun (fourierCoeff_congr_ae (Lp.coeFn_zero ℂ p circleMeasure)) n).trans
    ((integral_congr_ae (Filter.Eventually.of_forall fun t => smul_zero (fourier (T := (1 : ℝ)) (-n) t))).trans (integral_zero CircleT ℂ))
  add_mem' := fun {f g} hf hg n hn => (congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f g)) n).trans
    ((integral_congr_ae (Filter.Eventually.of_forall fun t => smul_add (fourier (T := (1 : ℝ)) (-n) t) (f t) (g t))).trans
      ((integral_add (((Lp.memLp f).integrable hp).bdd_mul (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => (ContinuousMap.norm_coe_le_norm (fourier (T := (1 : ℝ)) (-n)) t).trans_eq (fourier_norm (-n))))
        (((Lp.memLp g).integrable hp).bdd_mul (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => (ContinuousMap.norm_coe_le_norm (fourier (T := (1 : ℝ)) (-n)) t).trans_eq (fourier_norm (-n))))).trans
        ((congrArg₂ (· + ·) (hf n hn) (hg n hn)).trans (add_zero 0))))
  smul_mem' := fun c {f} hf n hn => (congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c f)) n).trans
    ((integral_congr_ae (Filter.Eventually.of_forall fun t => smul_comm (fourier (T := (1 : ℝ)) (-n) t) c (f t))).trans
      ((integral_smul c fun t => fourier (T := (1 : ℝ)) (-n) t • f t).trans ((congrArg (c • ·) (hf n hn)).trans (smul_zero c))))
noncomputable def H1Zero : Submodule ℂ L1Circle := fourierSubmodule 1 le_rfl (· ≤ 0)
noncomputable def HInfty : Submodule ℂ LInftyCircle := fourierSubmodule ⊤ le_top (· < 0)
abbrev HardyQuotient : Type := L1Circle ⧸ H1Zero
noncomputable def quotientMap : L1Circle →L[ℂ] HardyQuotient :=
  H1Zero.mkQ.mkContinuous 1 fun x => (Submodule.Quotient.norm_mk_le H1Zero x).trans_eq (one_mul ‖x‖).symm
def AttainsNorm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) : Prop := ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖
def NA (E F : Type*) [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] : Set (E →L[ℂ] F) := {T | AttainsNorm T}
def HasPropertyB (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] : Prop := ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] [Nontrivial Y], Dense (NA Y F)
def IsExplicitOpT0 (T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) : Prop := ∀ g : L1Circle, T₀ (quotientMap g) = WithLp.toLp 2 ![∫ t : CircleT, (g : CircleT → ℂ) t ∂circleMeasure, ∫ t : CircleT, fourier (T := (1 : ℝ)) 1 t * (g : CircleT → ℂ) t ∂circleMeasure]

theorem dual_isometry_HInfty_and_explicitOpT0 : IsClosed (H1Zero : Set L1Circle) ∧
    (∃ Φ : HInfty ≃ₗᵢ[ℂ] StrongDual ℂ HardyQuotient, ∀ (f : HInfty) (g : L1Circle),
      Φ f (quotientMap g) = ∫ t : CircleT, (f : CircleT → ℂ) t * (g : CircleT → ℂ) t ∂circleMeasure) ∧
    (∃ T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2), IsExplicitOpT0 T₀) := by sorry
theorem rank_eq_one_of_attainsNorm_extremePoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : HardyQuotient →L[ℂ] F) (hT : ‖T‖ = 1) {x : HardyQuotient} (hx : ‖x‖ = 1) (hTx : ‖T x‖ = 1)
    (hext : T x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : F) 1)) : Module.rank ℂ (LinearMap.range T.toLinearMap) = 1 := by sorry
theorem rank_le_one_of_mem_NA_strictConvex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [StrictConvexSpace ℝ F] (T : HardyQuotient →L[ℂ] F) (hT : T ∈ NA HardyQuotient F) : Module.rank ℂ (LinearMap.range T.toLinearMap) ≤ 1 := by sorry
theorem not_dense_NA_strictConvex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [StrictConvexSpace ℝ F] (hdim : 2 ≤ Module.rank ℂ F) : ¬ Dense (NA HardyQuotient F) := by sorry
theorem not_mem_closure_NA_of_finite_rank_ge_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [StrictConvexSpace ℝ F] (T : HardyQuotient →L[ℂ] F) (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (hrank : 2 ≤ Module.rank ℂ (LinearMap.range T.toLinearMap)) : T ∉ closure (NA HardyQuotient F) := by sorry
theorem not_hasPropertyB_strictConvex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [StrictConvexSpace ℝ F] (hdim : 2 ≤ Module.rank ℂ F) : ¬ HasPropertyB F := by sorry
theorem not_hasPropertyB_piLp (n : ℕ) (hn : 2 ≤ n) (p : ENNReal) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < ⊤) :
    StrictConvexSpace ℝ (PiLp p (fun _ : Fin n => ℂ)) ∧ 2 ≤ Module.rank ℂ (PiLp p (fun _ : Fin n => ℂ)) ∧
      ¬ Dense (NA HardyQuotient (PiLp p (fun _ : Fin n => ℂ))) ∧ ¬ HasPropertyB (PiLp p (fun _ : Fin n => ℂ)) := by sorry
theorem not_hasPropertyB_euclideanTwo : StrictConvexSpace ℝ (EuclideanSpace ℂ (Fin 2)) ∧
    ¬ Dense (NA HardyQuotient (EuclideanSpace ℂ (Fin 2))) ∧ ¬ HasPropertyB (EuclideanSpace ℂ (Fin 2)) := by sorry
theorem exists_rank_two_not_mem_closure_NA_of_open_extremePoints {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (hdim : 2 ≤ Module.rank ℂ F) (U : Set (Metric.sphere (0 : F) 1)) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_ext : ((↑) '' U : Set F) ⊆ Set.extremePoints ℝ (Metric.closedBall (0 : F) 1)) :
    ∃ T : HardyQuotient →L[ℂ] F, Module.rank ℂ (LinearMap.range T.toLinearMap) = 2 ∧ T ∉ closure (NA HardyQuotient F) := by sorry
theorem norm_explicitOpT0 (T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hT₀ : IsExplicitOpT0 T₀) : ‖T₀‖ = Real.sqrt 2 := by sorry
theorem infDist_explicitOpT0_NA_eq_one (T₀ : HardyQuotient →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hT₀ : IsExplicitOpT0 T₀) :
    Metric.infDist T₀ (NA HardyQuotient (EuclideanSpace ℂ (Fin 2))) = 1 := by sorry
end ComplexHardyQuotient
