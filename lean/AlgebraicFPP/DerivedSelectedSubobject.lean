import AlgebraicFPP.DerivedPreviousExact
import AlgebraicFPP.SubquotientTransport
import ClassicalFPP.SelectedSubquotientExactSequence

/-! Lifting a simple representation from a subobject by the long exact sequence. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace RightDerived
open Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]
  {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory (Representations.{0} P)]
  (F : C ⥤ Representations.{0} P) [F.Additive] [F.IsRightAdjoint]

/-- A simple constituent in degree $d$ of the subobject persists
in the middle object if it cannot occur in degree $d-1$ of the
quotient. In degree zero left exactness suffices. -/
theorem selected_of_previous_absent
    (S : ShortComplex C) (hS : S.ShortExact) (d : ℕ)
    {Z : Representations.{0} P} (hZ : Z.IsIrreducible)
    (hs : Representations.IsSubquotient Z ((F.rightDerived d).obj S.X₁))
    (ha : ∀ n : ℕ, n+1 = d →
      ¬ Representations.IsSubquotient Z ((F.rightDerived n).obj S.X₃)) :
    Representations.IsSubquotient Z ((F.rightDerived d).obj S.X₂) := by
  cases d with
  | zero =>
    let e := F.rightDerivedZeroIsoSelf
    haveI : Mono S.f := hS.mono_f
    let i := e.hom.app S.X₁ ≫ F.map S.f ≫ e.inv.app S.X₂
    exact hs.of_embedding i (injective_of_mono i)
  | succ n =>
    obtain ⟨E,hE,⟨e₁⟩,⟨e₂⟩,⟨e₃⟩⟩ := previous_exact F S hS n
    have h := hs.of_isos (Iso.refl Z) e₂.symm
    rcases Representations.IsSubquotient.of_exact hZ E hE h with h'|h'
    · exact (ha n rfl (h'.of_isos (Iso.refl Z) e₁)).elim
    exact h'.of_isos (Iso.refl Z) e₃

end RightDerived

end ClassicalFPP
