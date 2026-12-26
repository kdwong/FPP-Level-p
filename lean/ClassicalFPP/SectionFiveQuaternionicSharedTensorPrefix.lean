import ClassicalFPP.SectionFiveQuaternionicSharedTensorWeight
import ClassicalFPP.SectionFivePrefixCartanSum

/-! A shared inducing character gives the prefix Cartan eigenvalue on the actual compact tensor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
variable (s m : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "φ" => quaternionicResidualOrdinarySharedDiagonalCoordinate s m
variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The shared character supplies exactly the diagonal prefix eigenvalue
required in the established compact weight bound, including every rank-zero case. -/
theorem quaternionicSharedTensor_character_prefix
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (β : Fin s → ℤ) (w : U ⊗[ℂ] V)
    (h : let t := corestrictRationalComodule (φ).toCoalgHom (productRationalTensor c₁ c₂)
      ∀ z : Fin s → ℂˣ, RationalComodule.atPoint (SectionFour.diagonalLaurentEvaluation s z) t w =
        (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • w)
    (j : ℕ) (hj : j ≤ s) :
    ((quaternionicCompactMatrixAction (s + m) c₁ (minusculePrefixElement (s + m) j).val).rTensor V +
      (quaternionicCompactMatrixAction s c₂ (minusculePrefixElement s j).val).lTensor U) w =
        (∑ i : Fin s, if i.val < j then (β i : ℂ) else 0) • w := by
  classical
  let L₁ : minusculeCartan (I := Fin (s + m)) →ₗ[ℂ] Module.End ℂ (U ⊗[ℂ] V) :=
    ((LinearMap.rTensorHom V).comp (quaternionicCompactMatrixAction (s + m) c₁)).comp
      (minusculeCartan (I := Fin (s + m))).toSubmodule.subtype
  let L₂ : minusculeCartan (I := Fin s) →ₗ[ℂ] Module.End ℂ (U ⊗[ℂ] V) :=
    ((LinearMap.lTensorHom U).comp (quaternionicCompactMatrixAction s c₂)).comp
      (minusculeCartan (I := Fin s)).toSubmodule.subtype
  have hL := congrArg (L₁.flip w) (minusculePrefixElement_sum_front_coordinates s m j hj)
  have hR := congrArg (L₂.flip w) (minusculePrefixElement_sum_coordinates s j)
  simp only [map_sum, apply_ite, map_zero, LinearMap.flip_apply] at hL hR
  have hi (i : Fin s) :
      L₁ (minusculeDiagonal (Pi.single (i.castAdd m) 1)) w +
        L₂ (minusculeDiagonal (Pi.single i 1)) w = (β i : ℂ) • w :=
    quaternionicSharedTensor_character_coordinate s m c₁ c₂ β w h i
  change L₁ (minusculePrefixElement (s + m) j) w + L₂ (minusculePrefixElement s j) w = _
  calc
    _ = ∑ i : Fin s, if i.val < j then
        L₁ (minusculeDiagonal (Pi.single (i.castAdd m) 1)) w +
          L₂ (minusculeDiagonal (Pi.single i 1)) w else 0 := by
      rw [← hL, ← hR, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = ∑ i : Fin s, if i.val < j then (β i : ℂ) • w else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp only [hi]
    _ = _ := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp

end ClassicalFPP.SectionFive
