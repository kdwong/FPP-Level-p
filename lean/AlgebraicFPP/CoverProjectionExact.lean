import AlgebraicFPP.CoverAdjunction
import AlgebraicFPP.CoordinateRangeLift
import ClassicalFPP.RightDerivedProjection

/-! Exactness of projection to the compact quotient. -/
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

instance projection_additive : (F.projection hc).Additive :=
  (F.adjunction hc).right_adjoint_additive

theorem counit_image :
    LinearMap.range (linearMap ((F.adjunction hc).counit.app Y)) = F.descendingSpace Y := by
  rw [F.counit_eq hc Y]
  exact (F.part hc Y).image

theorem projection_surjective (hB : IsLinearlyReductive.{0} B)
    {Y Z : Representations.{0} Q} (f : Y ⟶ Z) (hs : Function.Surjective (linearMap f)) :
    Function.Surjective (linearMap ((F.projection hc).map f)) := by
  let X := (F.projection hc).obj Z
  let η := (F.adjunction hc).counit
  let i : X.V →ₗ[ℂ] Z.V := linearMap (η.app Z)
  have hi : (i.rTensor B).comp (corestrictRationalComodule F.coordinates.toCoalgHom
      X.coaction).coact = Z.coact.comp i := by
    rw [← F.pull_coaction X]
    exact (morphism_intertwines (η.app Z)).2.symm
  intro z
  obtain ⟨u,hu,he⟩ := lift_descending_vector F.coordinates.toCoalgHom hB
    X.coaction Y.coaction Z.coaction (linearMap f) (morphism_intertwines f).2.symm hs i hi z
  have h : u ∈ F.descendingSpace Y := hu
  rw [← F.counit_image hc Y] at h
  obtain ⟨v,hv⟩ := h
  refine ⟨v,F.counit_injective hc Z ?_⟩
  have hn := LinearMap.congr_fun (congrArg linearMap (η.naturality f)) v
  exact hn.trans ((congrArg (linearMap f) hv).trans he)

/-- The right adjoint to pullback is exact. No description of the
kernel on rational points is required. -/
theorem projection_exact (hB : IsLinearlyReductive.{0} B) :
    (F.projection hc).PreservesHomology := by
  letI : (F.projection hc).IsRightAdjoint := (F.adjunction hc).isRightAdjoint
  letI : (F.projection hc).PreservesEpimorphisms :=
    ⟨fun f _ ↦ GK.epi_of_surjective _ (F.projection_surjective hc hB f (GK.surjective f))⟩
  exact (F.projection hc).preservesHomology_of_preservesEpis_and_kernels

end AlgebraicCover

end ClassicalFPP
