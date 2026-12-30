import ClassicalFPP.SectionTenMultiplicity

/-! The Harish–Chandra subcategory and simple objects under inflation. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen.CentralQuotient

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} {r : J.CompactMap H}
  (q : CentralQuotient r)

include q in
theorem simple_iff (X : GK.{0} H) :
    Simple (r.restrict.obj X) ↔ Simple X := by
  let Y := r.restrict.obj X
  rw [GK.simple_iff, GK.simple_iff]
  constructor
  · intro h
    let _ := h
    have hn : Nontrivial Y.V :=
      IsSimpleModule.nontrivial (jointActionAlgebra Y.compactAction Y.lieAction) Y.V
    have : Nontrivial X.V := hn
    apply (isSimpleModule_jointActionModule_iff X.compactAction X.lieAction (W := X.V)).mpr
    intro S hK hL
    exact (isSimpleModule_jointActionModule_iff Y.compactAction Y.lieAction (W := Y.V)).mp h S
      (fun j ↦ hK (r.hom j)) hL
  intro h
  let _ := h
  have hn : Nontrivial X.V :=
    IsSimpleModule.nontrivial (jointActionAlgebra X.compactAction X.lieAction) X.V
  have : Nontrivial Y.V := hn
  apply (isSimpleModule_jointActionModule_iff Y.compactAction Y.lieAction (W := Y.V)).mpr
  intro S hK hL
  apply (isSimpleModule_jointActionModule_iff X.compactAction X.lieAction (W := X.V)).mp h S _ hL
  intro k
  obtain ⟨j,rfl⟩ := q.surjective k
  exact hK j

/-- Inflation restricted to Harish–Chandra objects. -/
abbrev liftHC (q : CentralQuotient r) (X : HC.{0} H) : HC.{0} J :=
  ⟨r.restrict.obj X.obj,(q.harishChandra_iff X.obj).mpr X.property⟩

theorem simple_liftHC (X : HC.{0} H) : Simple (q.liftHC X) ↔ Simple X :=
  (HC.simple_iff _).trans ((q.simple_iff X.obj).trans (HC.simple_iff X).symm)

include q in
theorem descendHC (X : HC.{0} J) (hx : TrivialOnKernel r X.obj) :
    ∃ Y : HC.{0} H, Nonempty (r.restrict.obj Y.obj ≅ X.obj) := by
  obtain ⟨Y,⟨e⟩⟩ := q.descent X.obj hx
  exact ⟨⟨Y,(q.harishChandra_iff Y).mp
    ((harishChandra J).prop_of_mono e.hom X.property)⟩,⟨e⟩⟩

end ClassicalFPP.SectionTen.CentralQuotient
