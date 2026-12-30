import AlgebraicFPP.CoordinateRangeAction
import AlgebraicFPP.ConnectedLieMap
import AlgebraicFPP.AlgebraicCover

/-! Lie stability of vectors descending through a covering of algebraic pairs. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour CompactFactor TauCeti.Comodule

namespace AlgebraicCover
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  (F : AlgebraicCover P Q)
  (Y : Representations.{0} Q)

/-- Lie action on the covering representation with the Lie algebra
regarded as the pullback of the adjoint representation of the quotient. -/
def descendingAction :
    letI := corestrictRationalComodule F.coordinates.toCoalgHom P.adjoint
    letI := Y.coaction
    letI := tensor ℂ B g Y.V
    Hom ℂ B (g ⊗[ℂ] Y.V) Y.V := by
  let c := corestrictRationalComodule F.coordinates.toCoalgHom P.adjoint
  letI := c
  letI := Y.coaction
  letI := tensor ℂ B g Y.V
  let T := TensorProduct.lift (Y.action.comp F.lie.symm.toLieHom).toLinearMap
  refine ⟨T,?_⟩
  apply colinear_of_algebraicPoints F.points
  intro k
  suffices T.comp (atPoint k (tensor ℂ B g Y.V)) = (atPoint k Y.coaction).comp T from
    LinearMap.congr_fun this
  apply TensorProduct.ext'
  intro x v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,atPoint_tensor k c Y.coaction]
  change Y.action (F.lie.symm (atPoint k c x)) (atPoint k Y.coaction v) =
    atPoint k Y.coaction (Y.action (F.lie.symm x) v)
  have he : F.lie.symm (atPoint k c x) = atPoint k Q.adjoint (F.lie.symm x) := by
    apply F.lie.injective
    change F.lie (F.lie.symm (atPoint k c x)) = F.lie (atPoint k Q.adjoint (F.lie.symm x))
    rw [F.lie.apply_symm_apply,F.adjoint,F.lie.apply_symm_apply]
    exact pairCoordinate_corestrict_atPoint F.coordinates P.adjoint k x
  rw [he,Y.atPoint_action]

theorem descendingAction_apply (x : g) (v : Y.V) :
    F.descendingAction Y (x ⊗ₜ[ℂ] v) = Y.action (F.lie.symm x) v := rfl

/-- A nonzero descending vector generates a simple module of the
connected covering group. Consequently every coefficient descends. -/
theorem descend_coaction_of_vector
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1) (hi : Y.IsIrreducible)
    (v : Y.V) (hv : v ≠ 0)
    (hd : Y.coact v ∈ LinearMap.range (F.coordinates.toCoalgHom.toLinearMap.lTensor Y.V)) :
    ∃ d : TauCeti.Comodule ℂ A Y.V, corestrictRationalComodule F.coordinates.toCoalgHom d =
      Y.coaction := by
  letI : LieRingModule h Y.V := LieRingModule.compLieHom Y.V Y.action
  letI : LieModule ℂ h Y.V := LieModule.compLieHom Y.V Y.action
  letI : LieModule.IsIrreducible ℂ h Y.V := Y.lieIrreducible_of_connected F.points hc hi
  let S : LieSubmodule ℂ h Y.V :=
    { (LinearMap.range (F.coordinates.toCoalgHom.toLinearMap.lTensor Y.V)).comap Y.coact with
      lie_mem := by
        intro x w hw
        have h₁ := action_in_coordinate_range F.coordinates P.adjoint Y.coaction
          (F.descendingAction Y) (F.lie x) w hw
        rw [F.descendingAction_apply,F.lie.symm_apply_apply] at h₁
        exact h₁ }
  have hs : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left (by
    intro he
    have h₀ : v ∈ S := hd
    rw [he] at h₀
    exact hv h₀)
  apply exists_corestrict_of_range F.coordinates.toCoalgHom F.injective
  intro w
  show w ∈ S
  rw [hs]
  exact LieSubmodule.mem_top w

end AlgebraicCover

end ClassicalFPP
