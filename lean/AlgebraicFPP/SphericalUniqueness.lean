import AlgebraicFPP.SphericalCharacterLine
import SharedGK.Subquotients.SubquotientCriterion

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A l} [R : P.Presentation]
  {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ}

/-- An irreducible spherical module is determined by its infinitesimal
character when the compact commutant acts on fixed vectors through the
center. No connectedness condition is imposed on the compact group. -/
theorem spherical_unique [FiniteDimensional ℂ l] (hred : RationalComodule.IsLinearlyReductive.{0} A)
    (hc : CentralModuloCharacter P.inclusion (fun _ ↦ 0))
    (X Y : Representations.{0} P) (hχX : HasInfinitesimalCharacter X.lieAction χ)
    (hχY : HasInfinitesimalCharacter Y.lieAction χ)
    (hX : Simple X) (hY : Simple Y)
    (hx : ∃ u : X.V, u ≠ 0 ∧ ∀ k, X.compactAction k u = u)
    (hy : ∃ v : Y.V, v ≠ 0 ∧ ∀ k, Y.compactAction k v = v) :
    Nonempty (X ≅ Y) := by
  obtain ⟨u,hu,hux⟩ := hx
  obtain ⟨v,hv,hvy⟩ := hy
  obtain ⟨f,hf⟩ := spherical_line_map X u hux
  obtain ⟨g,hg⟩ := spherical_line_map Y v hvy
  have hX' : X.IsIrreducible := X.simple_iff.mpr ((GK.simple_iff X).mp hX)
  have hY' : Y.IsIrreducible := Y.simple_iff.mpr ((GK.simple_iff Y).mp hY)
  refine iso_of_compact_character hred hc X Y hχX hχY hX' hY'
    (TauCeti.Comodule.trivial : TauCeti.Comodule ℂ A ℂ) (Module.finrank_self ℂ) f g 1
    (by rw [hf]; exact hu) (by rw [hg]; exact hv) ?_ ?_
  · intro D
    rw [hf,zero_smul]
    exact spherical_lie X u hux D
  · intro D
    rw [hg,zero_smul]
    exact spherical_lie Y v hvy D

end ClassicalFPP.ABPTV
