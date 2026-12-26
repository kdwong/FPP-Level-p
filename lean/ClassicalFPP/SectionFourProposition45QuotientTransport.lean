import ClassicalFPP.PairKernels

/-! Transport of the prescribed quotient through an induction isomorphism. -/

noncomputable section

open CategoryTheory

namespace ClassicalFPP.SectionFour

/-- An isomorphism of sources transports a specified surjection and
preserves any conclusion established for the transported surjection. -/
theorem prescribedQuotient_transport {A g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : PairCoordinates A g} {S T Y : GKModule.{0} P}
    (e : S ≅ T) (q : S ⟶ Y) (hq : Function.Surjective (GKModule.linearMap q))
    (F : (T ⟶ Y) → Prop)
    (hF : ∀ u, Function.Surjective (GKModule.linearMap u) → F u) :
    ∃ u : T ⟶ Y, (∃ e' : S ≅ T, e'.hom ≫ u = q) ∧
      Function.Surjective (GKModule.linearMap u) ∧ F u := by
  let u := e.inv ≫ q
  have hu : Function.Surjective (GKModule.linearMap u) :=
    hq.comp (GKModule.surjective_of_epi e.inv)
  exact ⟨u, ⟨e, e.hom_inv_id_assoc q⟩, hu, hF u hu⟩

end ClassicalFPP.SectionFour
