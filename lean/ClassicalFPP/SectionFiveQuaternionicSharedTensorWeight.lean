import ClassicalFPP.SectionFiveQuaternionicOrdinarySharedTangent
import ClassicalFPP.SectionFourRationalProductTangent

/-! Shared torus characters give the sum of the two original compact Cartan actions. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
variable (s m : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "φ" => quaternionicResidualOrdinarySharedDiagonalCoordinate s m
local notation "T" => DiagonalLaurentCoordinate (Fin s)
local notation "A" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : HopfAlgebra ℂ A := inferInstance
variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The shared torus differential on the actual external tensor product
is the sum of the two coordinate Cartan actions. -/
theorem quaternionicSharedTensor_coordinate_action
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (i : Fin s) (w : U ⊗[ℂ] V) :
    letI : TauCeti.Comodule ℂ A (U ⊗[ℂ] V) := productRationalTensor c₁ c₂
    lieAction (U ⊗[ℂ] V) (coordinateTangentMap (φ) (diagonalLaurentTangent i)) w =
      TensorProduct.map (quaternionicCompactMatrixAction (s + m) c₁
        (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val) LinearMap.id w +
      TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s c₂
        (minusculeDiagonal (Pi.single i 1)).val) w := by
  letI := c₁
  letI := c₂
  letI : TauCeti.Comodule ℂ A (U ⊗[ℂ] V) := productRationalTensor c₁ c₂
  have hL := congrArg (quaternionicCompactDefiningLieEquiv (s + m)).symm
    (quaternionicResidualOrdinarySharedDiagonal_tangent_left s m i)
  have hR := congrArg (quaternionicCompactDefiningLieEquiv s).symm
    (quaternionicResidualOrdinarySharedDiagonal_tangent_right s m i)
  simp only [LieEquiv.symm_apply_apply] at hL hR
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | tmul u v =>
    have hl := congrArg (fun D ↦ lieAction U D u) hL
    have hr := congrArg (fun D ↦ lieAction V D v) hR
    exact (SectionFour.productRationalTensor_tangent c₁ c₂
      (coordinateTangentMap (φ) (diagonalLaurentTangent i)) u v).trans
        (congrArg₂ (fun a b : U ⊗[ℂ] V ↦ a + b)
          (congrArg (fun x : U ↦ x ⊗ₜ[ℂ] v) hl)
          (congrArg (fun y : V ↦ u ⊗ₜ[ℂ] y) hr))

/-- A rational shared torus character differentiates to the corresponding
integer eigenvalue for the sum of the two compact Cartan actions. -/
theorem quaternionicSharedTensor_character_coordinate
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (β : Fin s → ℤ) (w : U ⊗[ℂ] V)
    (h : let t := corestrictRationalComodule (φ).toCoalgHom (productRationalTensor c₁ c₂)
      ∀ z : Fin s → ℂˣ, atPoint (SectionFour.diagonalLaurentEvaluation s z) t w =
        (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • w) (i : Fin s) :
    TensorProduct.map (quaternionicCompactMatrixAction (s + m) c₁
      (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val) LinearMap.id w +
    TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s c₂
      (minusculeDiagonal (Pi.single i 1)).val) w = (β i : ℂ) • w := by
  let c := productRationalTensor c₁ c₂
  letI := c
  let t := corestrictRationalComodule (φ).toCoalgHom c
  have hd : t.coact w = w ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
    apply diagonalLaurent_coact_of_separating_eigenvalues t
      (fun z : Fin s → ℂˣ ↦ (SectionFour.diagonalLaurentEvaluation s z).toLinearMap)
    · exact SectionFour.diagonalLaurentEvaluation_separates_monomials s
    · intro z
      change atPoint (SectionFour.diagonalLaurentEvaluation s z) t w =
        SectionFour.diagonalLaurentEvaluation s z (diagonalLaurentMonomial β) • w
      rw [SectionFour.diagonalLaurentEvaluation_monomial]
      exact h z
  have he : lieAction (U ⊗[ℂ] V) (coordinateTangentMap (φ) (diagonalLaurentTangent i)) w =
      (β i : ℂ) • w := by
    refine (SectionFour.transportedRationalCoaction_tangent c (φ) (diagonalLaurentTangent i) w).symm.trans ?_
    change LinearMap.tensorComponent (tangentFunctional T (diagonalLaurentTangent i)) (t.coact w) = _
    rw [diagonalLaurentTangent_functional, hd, LinearMap.tensorComponent_tmul,
      diagonalLaurentExponent_monomial]
  exact (quaternionicSharedTensor_coordinate_action s m c₁ c₂ i w).symm.trans he

end ClassicalFPP.SectionFive
