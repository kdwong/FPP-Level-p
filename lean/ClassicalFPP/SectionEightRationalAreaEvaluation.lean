import ClassicalFPP.SectionEightRationalAreas

/-! The evaluations on the individual planes determine the full rational intertwiner. -/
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

theorem rational_area_evaluation (b : M.obj.V →ₗ[ℂ] ℂ)
    (e : V ≃ₗ[ℂ] alternating (Index r δ))
    (h : letI := c
         letI := (inCoordinates R M).coaction
         ∃ T : (Fin r → ℂ) ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ A V M.obj.V,
           ∀ y v, b (T y v) = areaDual δ y (e v))
    (U : (Fin r → ℂ) ≃ₗ[ℂ] (R.action c).IntertwiningMap M.obj.compactAction)
    (hu : ∀ y i, b (U y (e.symm (basic (axis i 0) (axis i 1)))) = y i) :
    ∀ y v, b (U y v) = areaDual δ y (e v) := by
  letI := c
  letI := (inCoordinates R M).coaction
  obtain ⟨T,hT⟩ := h
  have hh : ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] (R.action c).IntertwiningMap M.obj.compactAction,
      ∀ y v, b (L y v) = areaDual δ y (e v) := by
    rw [← inCoordinates_compact R M]
    exact ⟨T.trans (R.homEquiv c (inCoordinates R M).coaction),hT⟩
  obtain ⟨L,hL⟩ := hh
  intro y v
  obtain ⟨z,hz⟩ := L.surjective (U y)
  have he : z = y := by
    funext i
    have hv := hu y i
    rw [← hz,hL,e.apply_symm_apply,areaDual_plane] at hv
    exact hv
  rw [← hz,hL,he]

end ClassicalFPP.SectionEight
