import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineBranching
import ClassicalFPP.PairCoordinateTransport

/-! Restriction and conjugation of compact types for the real group. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionNine
open ABPTV

/-- Restriction along the compact inclusion is rational. -/
theorem rational_compact_restriction
    {A B g l V : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup V] [Module ℂ V]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} {Q : GKCoordinates (ℂ ⊗[ℝ] B) l}
    (R : P.Presentation) (S : Q.Presentation)
    (p : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B))
    (j : S.K →* R.K) (hj : ∀ k, R.point (j k) = (S.point k).comp p.toAlgHom)
    (c : RationalRepresentation A V) :
    ∃ d : RationalRepresentation B V, S.action d = (R.action c).comp j := by
  refine ⟨corestrictRationalComodule p.toCoalgHom c,?_⟩
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro v
  refine (S.action_apply _ k v).trans ?_
  refine (SectionFour.pairCoordinate_corestrict_atPoint p c (S.point k) v).trans ?_
  rw [← hj]
  exact (R.action_apply c (j k) v).symm

/-- A normalizing operator sends an entire isotypic component into
the isotypic component of the conjugate representation. -/
theorem conjugate_isotypic {K U V W : Type} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (π : Representation ℂ K U)
    (σ : Representation ℂ K W) (ρ : Representation ℂ K V)
    (α : K → K) (e : V →ₗ[ℂ] V) (t : W ≃ₗ[ℂ] U)
    (he : ∀ k v, e (ρ (α k) v) = ρ k (e v))
    (ht : ∀ k w, t (σ k w) = π (α k) (t w)) :
    ∀ v ∈ isotypic π ρ, e v ∈ isotypic σ ρ := by
  refine map_isotypic (f := e) fun f u ↦ ?_
  let g : σ.IntertwiningMap ρ := by
    refine ⟨e.comp (f.toLinearMap.comp t.toLinearMap),fun k ↦ ?_⟩
    apply LinearMap.ext
    intro w
    change e (f (t (σ k w))) = ρ k (e (f (t w)))
    rw [ht]
    exact (congrArg e (LinearMap.congr_fun (f.isIntertwining' (α k)) (t w))).trans (he k _)
  refine ⟨g ⊗ₜ[ℂ] t.symm u,?_⟩
  change e (f (t (t.symm u))) = e (f u)
  rw [t.apply_symm_apply]

end ClassicalFPP.SectionNine
