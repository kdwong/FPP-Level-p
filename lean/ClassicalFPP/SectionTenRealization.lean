import ClassicalFPP.SectionTenNormalized
import ClassicalFPP.SectionTenSimple

/-! Ascending and descending an individual realization in Lemma 10.1. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen.CoverSquare

variable {K L K' L' g : Type} [Group K] [Group L] [Group K'] [Group L']
  [LieRing g] [LieAlgebra ℂ g] {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {H' : HarishChandraPair K' g} {J' : HarishChandraPair L' g}
  {U V : LieSubalgebra ℂ g} {h : J.Stable U} {h' : J'.Stable U}
  {l : J.Stable V} {l' : J'.Stable V} {d : h.Projection l} {d' : h'.Projection l'}
  {r : J.CompactMap H} {s : J'.CompactMap H'} {p : H'.CompactMap H}
  {q : J'.CompactMap J} (w : CoverSquare r s p q) (e : d.π = d'.π)

include w e in
theorem induced_iff (n : ℕ) (X : GK.{0} H) (Y : GK.{0} l.pair) :
    Nonempty (p.restrict.obj X ≅
      (s.rightCohomologicalInduction d' n).obj ((onStable q l l').restrict.obj Y)) ↔
    Nonempty (X ≅ (r.rightCohomologicalInduction d n).obj Y) := by
  have := w.ambient.fullyFaithful.faithful
  have := w.ambient.fullyFaithful.full
  let i := (w.induction e n).app Y
  exact ⟨fun ⟨f⟩ ↦ ⟨p.restrict.preimageIso (f ≪≫ i.symm)⟩,
    fun ⟨f⟩ ↦ ⟨p.restrict.mapIso f ≪≫ i⟩⟩

include w in
theorem kernel_of_induced (n : ℕ) (X : GK.{0} H) [Simple X] (Y : GK.{0} l'.pair)
    [Simple Y] (i : p.restrict.obj X ≅ (s.rightCohomologicalInduction d' n).obj Y) :
    TrivialOnKernel (onStable q l l') Y := by
  have := (w.ambient.simple_iff X).mpr (inferInstance : Simple X)
  have := Simple.of_iso i.symm
  have hf := (trivial_restrict p X).of_iso i
  intro y
  let z : p.hom.ker := ⟨s.hom y.val, by
    rw [MonoidHom.mem_ker, w.commute, show q.hom y.val = 1 from y.property, map_one]⟩
  let c := w.ambient.central_action z
  let b := w.levi.central_action y
  exact (b.induction_trivial_iff d' c s rfl n Y (id_nonzero _)).mp (hf z)

include w e in
/-- Every simple inducing datum of an inflated simple object descends
along with the realization. This includes the isomorphism of the given
Levi module with the inflation of the descended one. -/
theorem descend (n : ℕ) (X : GK.{0} H) [Simple X] (Y : HC.{0} l'.pair)
    [Simple Y] (i : p.restrict.obj X ≅ (s.rightCohomologicalInduction d' n).obj Y.obj) :
    ∃ Z : HC.{0} l.pair, Simple Z ∧ Nonempty ((onStable q l l').restrict.obj Z.obj ≅ Y.obj) ∧
      Nonempty (X ≅ (r.rightCohomologicalInduction d n).obj Z.obj) := by
  have := (HC.simple_iff Y).mp (inferInstance : Simple Y)
  let a := w.levi.stable l l'
  obtain ⟨Z, ⟨j⟩⟩ := a.descendHC Y (w.kernel_of_induced n X Y.obj i)
  have hs : Simple Z := (HC.simple_iff Z).mpr ((a.simple_iff _).mp (Simple.of_iso j))
  exact ⟨Z,hs,⟨j⟩,(w.induced_iff e n X Z.obj).mp
    ⟨i ≪≫ (s.rightCohomologicalInduction d' n).mapIso j.symm⟩⟩

end ClassicalFPP.SectionTen.CoverSquare
