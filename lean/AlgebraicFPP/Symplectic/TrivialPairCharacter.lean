import SharedGK.Modules.Basic
import AlgebraicFPP.CoveringCharacter
import ClassicalFPP.SectionFourCharacterTwistForms

/-! The trivial character of an algebraic pair and its action on
representations and compact types. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
universe u

def PairCharacter.trivialOn {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing L] [LieAlgebra ℂ L] (P : GKCoordinates B L) : PairCharacter P :=
  { value := 1
    differential := 0
    adjoint := by
      intro v
      change (0 : L →ₗ[ℂ] ℂ).rTensor B (P.adjoint.coact v) =
        (0 : ℂ) ⊗ₜ[ℂ] (1 : B)
      rw [LinearMap.rTensor_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
    tangent := by
      intro D
      change 0 = Coalgebra.counit (R := ℂ) (D.val 1)
      rw [D.val.map_one_eq_zero, map_zero] }

variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing L] [LieAlgebra ℂ L] {P : GKCoordinates B L} [P.Presentation]

theorem PairCharacter.trivialOn_unitary (γ : PairConjugation P) :
    (PairCharacter.trivialOn P).IsUnitary γ := by
  constructor
  · intro x
    change (0 : ℂ) = -conj (0 : ℂ)
    simp
  · intro k
    change conj ((γ.coordinate.point k).ofConv 1) * k.ofConv 1 = 1
    rw [map_one,map_one,map_one,one_mul]

theorem RationalComodule.shift_unit (V : Type u) [AddCommGroup V] [Module ℂ V] :
    shift V (1 : B) = LinearMap.id := by
  apply TensorProduct.ext'
  intro v b
  change v ⊗ₜ[ℂ] (b * (1 : B)) = v ⊗ₜ[ℂ] b
  rw [mul_one]

theorem PairCharacter.trivialOn_action (X : Representations.{u} P)
    (x : L) (v : X.V) :
    (pairCharacterTwist (PairCharacter.trivialOn P) X).action x v = X.action x v := by
  rw [pairCharacterTwist_action]
  change X.action x v + (0 : ℂ) • v = X.action x v
  rw [zero_smul,add_zero]

def PairCharacter.trivialOn_iso (X : Representations.{u} P) :
    pairCharacterTwist (PairCharacter.trivialOn P) X ≅ X := by
  refine Representations.isoOfLinearEquiv (X := pairCharacterTwist (PairCharacter.trivialOn P) X)
    (Y := X) (LinearEquiv.refl ℂ X.V) ?_
  refine ⟨fun x v ↦ PairCharacter.trivialOn_action X x v,?_⟩
  change X.coact.comp LinearMap.id = (LinearMap.id.rTensor B).comp
    (pairCharacterTwist (PairCharacter.trivialOn P) X).coact
  rw [pairCharacterTwist_coact,LinearMap.comp_id,LinearMap.rTensor_id,LinearMap.id_comp]
  change X.coact = (shift X.V (1 : B)).comp X.coact
  rw [shift_unit,LinearMap.id_comp]

theorem CompactType.translated_one {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    (τ : CompactType A) : τ.translated 1 = τ := by
  have he : (τ.translated 1).action = τ.action := by
    apply TauCeti.Comodule.ext
    change (shift (Fin τ.dim → ℂ) (1 : ℂ ⊗[ℝ] A)).comp τ.action.coact = τ.action.coact
    rw [shift_unit,LinearMap.id_comp]
  cases τ with
  | mk d a h =>
    suffices ∀ (b : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (Fin d → ℂ)) (hb), b = a →
        (CompactType.mk d b hb : CompactType A) = CompactType.mk d a h from
      this _ ((CompactType.mk d a h : CompactType A).translated 1).simple he
    rintro _ _ rfl
    rfl

end ClassicalFPP
