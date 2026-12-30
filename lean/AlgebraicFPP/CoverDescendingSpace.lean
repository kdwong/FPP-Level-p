import AlgebraicFPP.CoverDescendingAction
import AlgebraicFPP.CoordinateRangeMaps
import ClassicalFPP.PairSubquotients

/-! The largest submodule descending along a compact covering. -/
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

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace AlgebraicCover
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  (F : AlgebraicCover P Q)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (Y : Representations.{0} Q)

/-- The subspace of vectors all of whose matrix coefficients are
functions on the compact quotient. -/
def descendingSpace : Submodule ℂ Y.V :=
  (LinearMap.range (F.coordinates.toCoalgHom.toLinearMap.lTensor Y.V)).comap Y.coact

theorem descendingSpace_stable (x : h) (v : Y.V) (hv : v ∈ F.descendingSpace Y) :
    Y.action x v ∈ F.descendingSpace Y := by
  have ht := action_in_coordinate_range F.coordinates P.adjoint Y.coaction
    (F.descendingAction Y) (F.lie x) v hv
  rw [F.descendingAction_apply,F.lie.symm_apply_apply] at ht
  exact ht

/-- The largest submodule descending to the quotient pair. -/
def descendingSubmodule (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (Y : Representations.{0} Q) : Y.StableSubmodule := by
  letI := Y.coaction
  let T := lieStableSubcomoduleOfConnected F.points hc (F.descendingSpace Y) (by
    intro D v hv
    have he := LinearMap.congr_fun (Y.differential D) v
    exact he ▸ F.descendingSpace_stable Y (Q.inclusion D) v hv)
  exact ⟨T,F.descendingSpace_stable Y⟩

theorem descending_space_range :
    LinearMap.range (F.descendingSubmodule hc Y).inclusion = F.descendingSpace Y := by
  exact Submodule.range_subtype (F.descendingSpace Y)

theorem coaction_on_descending_space :
    ∃ d : TauCeti.Comodule ℂ A (F.descendingSubmodule hc Y).asGK.V,
      corestrictRationalComodule F.coordinates.toCoalgHom d =
        (F.descendingSubmodule hc Y).asGK.coaction := by
  let U := F.descendingSubmodule hc Y
  apply exists_corestrict_of_range F.coordinates.toCoalgHom F.injective
  intro v
  refine coordinate_mem_of_injective F.coordinates.toCoalgHom U.asGK.coaction Y.coaction
    U.inclusion U.inclusion_intertwines.2.symm (fun _ _ e ↦ Subtype.ext e) v ?_
  exact v.property

end AlgebraicCover

end ClassicalFPP
