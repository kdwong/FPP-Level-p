import AlgebraicFPP.HCObject
import ClassicalFPP.SectionEightCharacterAction
import ClassicalFPP.SectionEightAreaCoordinates

/-! The plane maps in the Harish-Chandra pair of an algebraic presentation. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups Representation
open scoped Classical TensorProduct
namespace ClassicalFPP.SectionEight
open ABPTV Areas
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2750
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g V : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : GKCoordinates A g} (R : P.Presentation)
  (M : HC.{0} R.pair) (c : TauCeti.Comodule ℂ A V) {r δ : ℕ}

/-- Transport the rational compact maps, retaining the normalization at
each plane in the original character fibre. -/
theorem rational_area_equiv (b : M.obj.V →ₗ[ℂ] ℂ)
    (e : V ≃ₗ[ℂ] alternating (Index r δ)) :
    letI := c
    letI := (inCoordinates R M).coaction
    ∀ T : (Fin r → ℂ) ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ A V M.obj.V,
    (∀ y v, b (T y v) = areaDual δ y (e v)) →
    ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] (R.action c).IntertwiningMap M.obj.compactAction,
      ∀ y i, b (L y (e.symm (basic (axis i 0) (axis i 1)))) = y i := by
  let := c
  let := (inCoordinates R M).coaction
  intro T hT
  have h : ∃ L : (Fin r → ℂ) ≃ₗ[ℂ]
        (R.action c).IntertwiningMap (R.action (inCoordinates R M).coaction),
      ∀ y i, b (L y (e.symm (basic (axis i 0) (axis i 1)))) = y i := by
    refine ⟨T.trans (R.homEquiv c (inCoordinates R M).coaction),fun y i ↦ ?_⟩
    change b (T y (e.symm (basic (axis i 0) (axis i 1)))) = y i
    rw [hT,e.apply_symm_apply,areaDual_plane]
  rwa [inCoordinates_compact R M] at h

/-- The algebraic intertwining condition on the character line fixes
the action of the entire compact group on its image. -/
theorem character_section (z : V) (χ : R.K → ℂ) (hχ : ∀ k, R.action c k z = χ k • z) :
    letI := c
    letI := (inCoordinates R M).coaction
    ∀ j : TauCeti.Comodule.Hom ℂ A V M.obj.V,
    ∀ k, M.obj.compactAction k (j z) = χ k • j z := by
  let := c
  let := (inCoordinates R M).coaction
  intro j k
  rw [← inCoordinates_compact R M]
  have h := (R.homEquiv c (inCoordinates R M).coaction j).isIntertwining _ _ k z
  rw [hχ,map_smul] at h
  exact h.symm

end ClassicalFPP.SectionEight
