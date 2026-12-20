import ClassicalFPP.SectionFourLemma47ContinuousTrace
import ClassicalFPP.SectionFourLemma47FibreDefiningModule
import ClassicalFPP.SectionFourLemma47Normalization

/-! Continuous split characters with the prescribed determinant
differentials. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (d : Fin n → ℝ)

local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "M" => lemma47SplitLeviPair d
local notation "N" => lemma47SplitRelativeData d
local notation "p" => lemma47OriginalSplitParabolicLie n d

private theorem splitFibreDefining_trace (a : ℝ) (x : L) :
    LinearMap.trace ℂ (lemma47SplitFibreDefiningModule d a).V
      ((lemma47SplitFibreDefiningModule d a).action x) = lemma47SplitFibreTrace d a x := by
  let E := lemma47SplitFibreDefiningEquiv d a
  let T := (lemma47SplitFibreDefiningModule d a).action x
  let X := lemma47SplitFibreLieHom d a x
  have h : E.conj T = X.toLin' := by
    apply LinearMap.ext
    intro v
    have he := lemma47SplitFibreDefiningEquiv_action d a x (E.symm v)
    change E (T (E.symm v)) = X.mulVec v
    change E (T (E.symm v)) = X.mulVec (E (E.symm v)) at he
    rwa [E.apply_symm_apply] at he
  change LinearMap.trace ℂ _ T = X.trace
  rw [← LinearMap.trace_conj' T E, h, Matrix.trace_toLin'_eq]

/-- The determinant differential of a split factor is rationally
invariant under the compact Levi. -/
theorem lemma47SplitFibreTrace_adjoint (a : ℝ) (x : L) :
    (lemma47SplitFibreTrace d a).rTensor B ((M).adjoint.coact x) =
      lemma47SplitFibreTrace d a x ⊗ₜ[ℂ] (1 : B) := by
  let U := lemma47SplitFibreDefiningModule d a
  let E := lemma47SplitFibreDefiningEquiv d a
  let _ : FiniteDimensional ℂ U.V := FiniteDimensional.of_injective E.toLinearMap E.injective
  let χ := pairDeterminantCharacter U 1
  have h : χ.differential.toLinearMap = lemma47SplitFibreTrace d a := by
    apply LinearMap.ext
    intro y
    change χ.differential y = _
    simp only [χ, pairDeterminantCharacter,
      Nat.cast_one, one_smul]
    exact splitFibreDefining_trace d a y
  have he := χ.adjoint x
  change χ.differential.toLinearMap.rTensor B ((M).adjoint.coact x) =
    χ.differential.toLinearMap x ⊗ₜ[ℂ] (1 : B) at he
  rwa [h] at he

private def splitFibreTraceOnParabolic (a : ℝ) : (p) →ₗ[ℂ] ℂ :=
  (lemma47SplitFibreTrace d a).comp (lemma47OriginalSplitLeviProjection n d).toLinearMap

private theorem splitFibreTraceOnParabolic_bracket (a : ℝ) (x y : p) :
    splitFibreTraceOnParabolic d a ⁅x, y⁆ = 0 := by
  change lemma47SplitFibreTrace d a ((lemma47OriginalSplitLeviProjection n d) ⁅x, y⁆) = 0
  rw [LieHom.map_lie, lemma47SplitFibreTrace_lie]

private theorem splitFibreTraceOnParabolic_adjoint (a : ℝ) (x : p) :
    (splitFibreTraceOnParabolic d a).rTensor B ((lemma47SplitParabolicPair d).adjoint.coact x) =
      splitFibreTraceOnParabolic d a x ⊗ₜ[ℂ] (1 : B) := by
  have h := LinearMap.congr_fun (lemma47SplitParabolicProjection_adjoint d) x
  change (lemma47OriginalSplitLeviProjection n d).toLinearMap.rTensor B
      ((lemma47SplitParabolicPair d).adjoint.coact x) =
    (M).adjoint.coact ((lemma47OriginalSplitLeviProjection n d) x) at h
  unfold splitFibreTraceOnParabolic
  rw [LinearMap.rTensor_comp_apply, h, lemma47SplitFibreTrace_adjoint]
  rfl

private theorem splitFibreTraceOnParabolic_compact (a : ℝ) (D : AlgebraicGroupLieAlgebra ℂ B) :
    splitFibreTraceOnParabolic d a ((lemma47SplitParabolicPair d).inclusion D) = 0 := by
  have he := DFunLike.congr_fun (N).projection_inclusion D
  change lemma47SplitFibreTrace d a ((N).projection ((N).parabolicPair.inclusion D)) = 0
  change (N).projection ((N).parabolicPair.inclusion D) = (M).inclusion D at he
  rw [he]
  exact lemma47SplitFibreTrace_compact_tangent d a D

/-- A continuous character on a split determinant factor, with
prescribed complex differential and trivial compact character. -/
def lemma47SplitDeterminantParameter (a : ℝ) (t : ℂ) :
    PairCharacter (lemma47SplitParabolicPair d) :=
  { value := 1
    differential :=
      { toLinearMap := t • splitFibreTraceOnParabolic d a
        map_lie' := by
          intro x y
          change t * splitFibreTraceOnParabolic d a ⁅x, y⁆ = ⁅_, _⁆
          rw [splitFibreTraceOnParabolic_bracket, mul_zero]
          simp only [Ring.lie_def, mul_comm, sub_self] }
    adjoint := by
      intro x
      change (t • splitFibreTraceOnParabolic d a).rTensor B
        ((lemma47SplitParabolicPair d).adjoint.coact x) =
        (t • splitFibreTraceOnParabolic d a x) ⊗ₜ[ℂ] (1 : B)
      rw [LinearMap.rTensor_smul, LinearMap.smul_apply, splitFibreTraceOnParabolic_adjoint]
      exact TensorProduct.smul_tmul' _ _ _
    tangent := by
      intro D
      have h1 : tangentFunctional B D 1 = 0 := by
        change Coalgebra.counit (R := ℂ) (D.val 1) = 0
        rw [D.val.map_one_eq_zero, map_zero]
      change t * splitFibreTraceOnParabolic d a ((lemma47SplitParabolicPair d).inclusion D) = _
      rw [splitFibreTraceOnParabolic_compact, mul_zero]
      exact h1.symm }

theorem lemma47SplitDeterminantParameter_differential (a : ℝ) (t : ℂ) (x : p) :
    (lemma47SplitDeterminantParameter d a t).differential x =
      t * lemma47SplitFibreTrace d a ((lemma47OriginalSplitLeviProjection n d) x) := rfl


/-- A continuous determinant exponent defines an algebraic character of
the actual split Levi pair, with trivial compact value. -/
def lemma47SplitLeviDeterminantParameter (a : ℝ) (t : ℂ) : PairCharacter (M) := by
  let U := lemma47SplitFibreDefiningModule d a
  let E := lemma47SplitFibreDefiningEquiv d a
  let _ : FiniteDimensional ℂ U.V := FiniteDimensional.of_injective E.toLinearMap E.injective
  let ψ := pairDeterminantCharacter U 1
  exact OrdinaryInduction.trivialCompactScale (M) ψ (fun D ↦ by
    change ((1 : ℕ) : ℂ) * LinearMap.trace ℂ U.V (U.action ((M).inclusion D)) = 0
    rw [Nat.cast_one, one_mul, splitFibreDefining_trace]
    exact lemma47SplitFibreTrace_compact_tangent d a D) t

theorem lemma47SplitLeviDeterminantParameter_differential (a : ℝ) (t : ℂ) (x : L) :
    (lemma47SplitLeviDeterminantParameter d a t).differential x =
      t * lemma47SplitFibreTrace d a x := by
  change t * (((1 : ℕ) : ℂ) * LinearMap.trace ℂ (lemma47SplitFibreDefiningModule d a).V
      ((lemma47SplitFibreDefiningModule d a).action x)) = _
  rw [Nat.cast_one, one_mul, splitFibreDefining_trace]

/-- The parabolic determinant parameter is the pullback of the Levi
parameter by the actual Levi projection. -/
theorem lemma47SplitDeterminantParameter_differential_of_levi
    (a : ℝ) (t : ℂ) (x : p) :
    (lemma47SplitDeterminantParameter d a t).differential x =
      (lemma47SplitLeviDeterminantParameter d a t).differential
        ((lemma47OriginalSplitLeviProjection n d) x) := by
  rw [lemma47SplitDeterminantParameter_differential,
    lemma47SplitLeviDeterminantParameter_differential]

/-- The continuous inducing character obtained from the prescribed
determinant exponents on a finite family of split factors. -/
def lemma47SplitDeterminantParameters {J : Type} [Fintype J] (a : J → ℝ) (t : J → ℂ) :
    PairCharacter (lemma47SplitParabolicPair d) := by
  let χ (j : J) := lemma47SplitDeterminantParameter d (a j) (t j)
  let D : (p) →ₗ[ℂ] ℂ := ∑ j, (χ j).differential.toLinearMap
  refine
    { value := 1
      differential := ⟨D, ?_⟩
      adjoint := ?_
      tangent := ?_ }
  · intro x y
    change D ⁅x, y⁆ = ⁅D x, D y⁆
    simp only [D, LinearMap.sum_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
      Ring.lie_def, mul_comm, sub_self, Finset.sum_const_zero]
  · intro x
    change D.rTensor B ((lemma47SplitParabolicPair d).adjoint.coact x) =
      D x ⊗ₜ[ℂ] (1 : B)
    change (LinearMap.rTensorHom B (∑ j, (χ j).differential.toLinearMap))
      ((lemma47SplitParabolicPair d).adjoint.coact x) = D x ⊗ₜ[ℂ] (1 : B)
    simp only [map_sum, D, LinearMap.sum_apply, TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro j _
    exact (χ j).adjoint x
  · intro E
    have h : tangentFunctional B E 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (E.val 1) = 0
      rw [E.val.map_one_eq_zero, map_zero]
    change D ((lemma47SplitParabolicPair d).inclusion E) = tangentFunctional B E 1
    rw [h]
    simp only [D, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have he := (χ j).tangent E
    change (χ j).differential ((lemma47SplitParabolicPair d).inclusion E) =
      tangentFunctional B E 1 at he
    exact he.trans h

theorem lemma47SplitDeterminantParameters_differential {J : Type} [Fintype J]
    (a : J → ℝ) (t : J → ℂ) (x : p) :
    (lemma47SplitDeterminantParameters d a t).differential x =
      ∑ j, t j * lemma47SplitFibreTrace d (a j) ((lemma47OriginalSplitLeviProjection n d) x) := by
  change (∑ j, (lemma47SplitDeterminantParameter d (a j) (t j)).differential.toLinearMap) x = _
  simp only [LinearMap.sum_apply, LieHom.coe_toLinearMap, lemma47SplitDeterminantParameter_differential]

theorem lemma47SplitDeterminantParameters_value {J : Type} [Fintype J]
    (a : J → ℝ) (t : J → ℂ) : (lemma47SplitDeterminantParameters d a t).value = 1 :=
  rfl

end ClassicalFPP.SectionFour
