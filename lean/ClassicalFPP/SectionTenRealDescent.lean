import ClassicalFPP.CoordinateConjugation
import ClassicalFPP.RetainedHopfDescent
import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.RationalPointSeparation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! Descent of the coordinate ring of a compact Levi to the reals. -/
noncomputable section
open Langlands.Forms WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CoordinateConjugation
open RationalComodule
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] (γ : CoordinateConjugation B)

/-- Antipode compatibility follows from inversion on the complex points. -/
theorem conjugation_antipode (hB : AlgebraicPointsSeparate B) (x : B) :
    γ.equiv (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (γ.equiv x) := by
  apply hB
  intro p
  have he := congrArg (fun q : WithConv (B →ₐ[ℂ] ℂ) ↦ q.ofConv x)
    (γ.point_inv (toConv p))
  apply (starRingEnd ℂ).injective
  exact he.symm

private theorem aut_cases (z : ℂ ≃ₐ[ℝ] ℂ) : z = 1 ∨ z = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj z.toAlgHom with h | h
  · left; exact AlgEquiv.coe_toAlgHom_injective h
  · right; exact AlgEquiv.coe_toAlgHom_injective h

private theorem conjugation_ne_one : Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := by
  intro h
  have hi := congrArg (fun z : ℂ ≃ₐ[ℝ] ℂ ↦ (z Complex.I).im) h
  norm_num at hi

section
variable [Algebra ℝ B] [IsScalarTower ℝ ℂ B]

private def realAutomorphism : B ≃ₐ[ℝ] B where
  __ := γ.equiv.toEquiv
  map_mul' := γ.map_mul
  map_add' := γ.equiv.map_add
  commutes' x := by
    change γ.equiv (algebraMap ℝ B x) = _
    rw [IsScalarTower.algebraMap_apply ℝ ℂ B,Algebra.algebraMap_eq_smul_one,
      γ.equiv.map_smulₛₗ,γ.map_one]
    simp

/-- The involution gives a semilinear action of the quadratic Galois group. -/
private def galoisAction : (ℂ ≃ₐ[ℝ] ℂ) →* (B ≃ₐ[ℝ] B) where
  toFun z := if z = 1 then 1 else γ.realAutomorphism
  map_one' := if_pos rfl
  map_mul' z w := by
    rcases aut_cases z with rfl | rfl <;> rcases aut_cases w with rfl | rfl
    · simp
    · simp
    · simp
    · have h : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) := by ext; simp
      simp only [h,if_true,if_neg conjugation_ne_one]
      exact AlgEquiv.ext fun x ↦ (γ.involutive x).symm

private theorem action_conj (x : B) : γ.galoisAction Complex.conjAe x = γ.equiv x := by
  change (if Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) then 1 else γ.realAutomorphism) x = _
  rw [if_neg conjugation_ne_one]
  rfl

private theorem semilinear (z : ℂ ≃ₐ[ℝ] ℂ) (c : ℂ) (x : B) :
    γ.galoisAction z (c • x) = z c • γ.galoisAction z x := by
  rcases aut_cases z with rfl | rfl
  · rw [_root_.map_one]; rfl
  rw [action_conj,action_conj]
  exact γ.equiv.map_smulₛₗ _ _

private theorem comul_compatible (z : ℂ ≃ₐ[ℝ] ℂ) (x : B) :
    semilinearTensorSquare γ.galoisAction γ.semilinear z (Coalgebra.comul (R := ℂ) x) =
      Coalgebra.comul (R := ℂ) (γ.galoisAction z x) := by
  rcases aut_cases z with rfl | rfl
  · rw [_root_.map_one,AlgEquiv.one_apply]
    generalize Coalgebra.comul (R := ℂ) x = t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add,ha,hb]
    | tmul a b => rw [semilinearTensorSquare_tmul,_root_.map_one]; rfl
  rw [action_conj,γ.comul]
  generalize Coalgebra.comul (R := ℂ) x = t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a b => rw [semilinearTensorSquare_tmul,action_conj,action_conj,TensorProduct.congr_tmul]

private theorem counit_compatible (z : ℂ ≃ₐ[ℝ] ℂ) (x : B) :
    Coalgebra.counit (R := ℂ) (γ.galoisAction z x) = z (Coalgebra.counit (R := ℂ) x) := by
  rcases aut_cases z with rfl | rfl
  · rw [_root_.map_one]; rfl
  rw [action_conj]
  exact γ.counit x

private theorem antipode_compatible (hB : AlgebraicPointsSeparate B)
    (z : ℂ ≃ₐ[ℝ] ℂ) (x : B) :
    γ.galoisAction z (HopfAlgebra.antipode ℂ x) =
      HopfAlgebra.antipode ℂ (γ.galoisAction z x) := by
  rcases aut_cases z with rfl | rfl
  · rw [_root_.map_one]; rfl
  rw [action_conj,action_conj,γ.conjugation_antipode hB]

end

private local instance : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

include γ in
/-- A semilinear involution respecting comultiplication and counit
exhibits a finite type complex group as a complexification. -/
theorem exists_real_form [Algebra.FiniteType ℂ B] :
    ∃ (D : Type) (d : CommRing D) (_ : @HopfAlgebra ℝ D _ d.toSemiring),
      Nonempty ((ℂ ⊗[ℝ] D) ≃ₐc[ℂ] B) := by
  letI : Algebra ℝ B := Algebra.compHom B (algebraMap ℝ ℂ)
  letI : IsScalarTower ℝ ℂ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : IsReduced B := isReduced_finiteType_hopf
  have hB := algebraicPointsSeparate_of_reduced_finiteType B
  letI hD := fixedHopfAlgebra γ.galoisAction γ.semilinear γ.comul_compatible
    γ.counit_compatible (γ.antipode_compatible hB)
  exact ⟨fixedSubalgebra γ.galoisAction,_,hD,⟨fixedHopfAlgebraBaseChange γ.galoisAction
    γ.semilinear γ.comul_compatible γ.counit_compatible (γ.antipode_compatible hB)⟩⟩

end ClassicalFPP.CoordinateConjugation
