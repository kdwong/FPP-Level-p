import AlgebraicFPP.GenericOrdinaryParameters

/-! Two affine parameterizations of one dual space. -/


noncomputable section
open CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP.SectionThree
open ABPTV OrdinaryInduction OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g)} [P.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

  {E₁ E₂ : Type} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]

/-- A common parameter may be lifted to two distinct parameter spaces.
Only the direction of a line through the specified point must be lifted. -/
theorem GenericOrder.of_generic_lifts
    (M : E₁ → ClassicalFPP.Representations.{0} P) (N : E₂ → ClassicalFPP.Representations.{0} P)
    (f : E₁ →ₗ[ℂ] E) (g' : E₂ →ₗ[ℂ] E)
    (ν : E₁) (ν' : E₂) (hν : f ν = g' ν')
    (hf : Function.Surjective f) (hg : Function.Surjective g')
    (hM : ∀ z, (M ν).HasAffineMotion (fun t : ℂ ↦ M (ν + t • z)))
    (hN : ∀ z, (N ν').HasAffineMotion (fun t : ℂ ↦ N (ν' + t • z)))
    (h : Generic (fun μ ↦ ∀ x y, f x = μ → g' y = μ → Nonempty (M x ≅ N y))) :
    GenericOrder (M ν) (N ν') := by
  obtain ⟨n,L,S,hn,hc,he⟩ := h.finite_normals
  obtain ⟨z,hz⟩ := exists_line_infinite_regular L hn S hc (f ν)
    (fun μ ↦ ∀ x y, f x = μ → g' y = μ → Nonempty (M x ≅ N y)) he
  obtain ⟨v,hv⟩ := hf z
  obtain ⟨w,hw⟩ := hg z
  refine ⟨_,_,hM v,hN w,hz.mono ?_⟩
  intro t ht
  exact ht _ _ (by rw [map_add, map_smul, hv]) (by rw [map_add, map_smul, hw, hν])

end ClassicalFPP.SectionThree
