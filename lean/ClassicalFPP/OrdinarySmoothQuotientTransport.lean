import ClassicalFPP.PairCategory
import ClassicalFPP.PointRepresentation

/-! Transport of the prescribed ordinary quotient through an
identification with smooth induction. -/

noncomputable section

open CategoryTheory Representation WithConv
open ClassicalFPP.RationalComodule

set_option autoImplicit false

namespace ClassicalFPP.OrdinaryInduction

universe u

/-- Under a compact and Lie equivariant comparison, the prescribed quotient
from ordinary induction is the quotient from smooth induction obtained by
composition with the inverse comparison. The target and the original quotient
map are identified by the displayed equality. -/
theorem prescribedQuotient_through_smoothComparison
    {A g K W : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g] [Group K]
    [AddCommGroup W] [Module ℂ W] {P : AlgebraicPair A g}
    (S Q : PairModule.{u} P) (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (π : Representation ℂ K W) (Γ : g →ₗ[ℂ] Module.End ℂ W)
    (e : Representation.Equiv ((pointRepresentation S.coaction).comp κ) π)
    (he : ∀ Y x, e (S.action Y x) = Γ Y (e x))
    (q : S ⟶ Q) (hq : Function.Surjective (PairModule.linearMap q)) :
    ∃ q' : π.IntertwiningMap ((pointRepresentation Q.coaction).comp κ),
      Function.Surjective q' ∧ (∀ Y w, q' (Γ Y w) = Q.action Y (q' w)) ∧
        ∀ x, q' (e x) = PairModule.linearMap q x := by
  let qK : Representation.IntertwiningMap ((pointRepresentation S.coaction).comp κ)
      ((pointRepresentation Q.coaction).comp κ) :=
    ⟨PairModule.linearMap q, fun k ↦ LinearMap.ext fun x ↦
      (atPoint_natural (κ k).ofConv (PairModule.linearMap q)
        (PairModule.morphism_intertwines q).2.symm x).symm⟩
  let q' := qK.comp e.symm.toIntertwiningMap
  have hc (x : S.V) : q' (e x) = PairModule.linearMap q x := by
    change PairModule.linearMap q (e.toLinearEquiv.symm (e.toLinearEquiv x)) =
      PairModule.linearMap q x
    rw [e.toLinearEquiv.symm_apply_apply]
  refine ⟨q', ?_, ?_, hc⟩
  · intro y
    obtain ⟨x, hx⟩ := hq y
    exact ⟨e x, (hc x).trans hx⟩
  · intro Y w
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective w
    change q' (Γ Y (e x)) = Q.action Y (q' (e x))
    rw [← he, hc, hc]
    exact (PairModule.morphism_intertwines q).1 Y x

end ClassicalFPP.OrdinaryInduction
