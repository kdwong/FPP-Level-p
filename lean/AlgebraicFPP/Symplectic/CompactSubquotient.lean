import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.CompactBottomCartan

/-! Selection of the simple constituent containing a compact type. -/
noncomputable section
open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 430000

namespace ClassicalFPP.Representations
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]

theorem simple_subquotient_of_occurs (X : Representations.{0} P)
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (δ : CompactType A) (hδocc : δ.Occurs X.coaction) :
    ∃ Y : Representations.{0} P, Y.IsIrreducible ∧ IsSubquotient Y X ∧ δ.Occurs Y.coaction := by
  let _ := δ.action
  let _ := X.coaction
  obtain ⟨F, hF⟩ := hδocc
  obtain ⟨Y, N, i, q, hY, hi, hq, g, _, hg⟩ :=
    X.exists_irreducible_subquotient_preserving_compact_type hC δ.action δ.simple.2 F hF
  let _ := N.coaction
  let _ := Y.coaction
  let fY := (toComoduleHom (morphism_intertwines q)).comp g
  have hYocc : δ.Occurs Y.coaction := by
    refine ⟨fY, fun h ↦ ?_⟩
    let _ : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
    obtain ⟨w, hw⟩ := exists_ne (0 : Fin δ.dim → ℂ)
    have he := LinearMap.congr_fun h w
    exact hw (hg (he.trans (map_zero ((linearMap q).comp g.toLinearMap)).symm))
  exact ⟨Y, hY, ⟨N, i, q, hi, hq⟩, hYocc⟩

end ClassicalFPP.Representations
