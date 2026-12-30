import AlgebraicFPP.Symplectic.QuaternionicRows
import Mathlib.Data.Multiset.UnionInter

/-! The maximally paired Cartan of a quaternionic symplectic module. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionFive.CartanData

def opposite (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

private def fixedPair (x : ℝ) : ℝ × ℝ := (x, 0)

private theorem split_opposites (M : Multiset (ℝ × ℝ)) (hs : M.map opposite = M) :
    ∃ (P : Multiset (ℝ × ℝ)) (D : Multiset ℝ), (∀ z ∈ P, 0 < z.2) ∧
      M = D.map fixedPair + P + P.map opposite := by
  let Z := M.filter (fun z ↦ z.2 = 0)
  let P := M.filter (fun z ↦ 0 < z.2)
  let N := M.filter (fun z ↦ z.2 < 0)
  have hz : (Z.map Prod.fst).map fixedPair = Z := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr (f := fixedPair ∘ Prod.fst) (g := id) rfl ?_).trans
      (Multiset.map_id Z)
    intro z h
    exact Prod.ext rfl (Multiset.mem_filter.mp h).2.symm
  have hn : N = P.map opposite := by
    have he : (fun z : ℝ × ℝ ↦ z.2 < 0) ∘ opposite = (fun z ↦ 0 < z.2) := by
      funext z
      simp [opposite]
    unfold N
    conv_lhs => rw [← hs, Multiset.filter_map]
    simp only [he,P] <;> rfl
  refine ⟨P, Z.map Prod.fst, fun _ h ↦ (Multiset.mem_filter.mp h).2, ?_⟩
  rw [hz, ← hn]
  apply Multiset.ext.mpr
  intro z
  simp only [Z,P,N, Multiset.count_add,Multiset.count_filter]
  rcases lt_trichotomy z.2 0 with h|h|h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

/-- Suppose the two row multiplicities at each content differ by at
most one. A multiset of split differences invariant under negation at
each content then determines a maximally paired Cartan. A repeated zero
is used in a pair whenever both rows still contain the same content. -/
theorem of_opposites (A B : Multiset ℝ) (M : Multiset (ℝ × ℝ))
    (hb : ∀ x, A.count x ≤ B.count x + 1 ∧ B.count x ≤ A.count x + 1)
    (hm : M.map Prod.fst = A + B) (hs : M.map opposite = M) :
    ∃ f : CartanData, f.top = A ∧ f.bottom = B ∧ f.cartan = M := by
  obtain ⟨P,D,hP,h⟩ := split_opposites M hs
  have hrow : D + P.map Prod.fst + P.map Prod.fst = A + B := by
    rw [h,Multiset.map_add,Multiset.map_add,Multiset.map_map,Multiset.map_map] at hm
    change D.map id + P.map Prod.fst + P.map Prod.fst = _ at hm
    rwa [Multiset.map_id] at hm
  let L := (A ∩ B) - P.map Prod.fst
  have count (x) : D.count x + (P.map Prod.fst).count x + (P.map Prod.fst).count x =
      A.count x + B.count x := by
    simpa only [Multiset.count_add] using congrArg (Multiset.count x) hrow
  have hL : P.map Prod.fst + L = A ∩ B := by
    apply Multiset.ext.mpr
    intro x
    have := count x
    obtain ⟨ha,hb'⟩ := hb x
    simp only [L, Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega
  have hd : D = (A - B + (B - A)) + L + L := by
    apply Multiset.ext.mpr
    intro x
    have := count x
    obtain ⟨ha,hb'⟩ := hb x
    simp only [L,Multiset.count_add,Multiset.count_sub, Multiset.count_inter]
    omega
  let f : CartanData :=
    { upper := A - B
      lower := B - A
      pairs := P + L.map fixedPair
      disjoint := by
        intro x hx hx'
        rw [← Multiset.count_pos,Multiset.count_sub] at hx hx'
        omega
      dominant := by
        intro z hz
        rcases Multiset.mem_add.mp hz with hp|hl
        · exact (hP _ hp).le
        obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hl
        exact le_rfl }
  have hp : f.pairs.map Prod.fst = A ∩ B := by
    change (P + L.map fixedPair).map Prod.fst = _
    rw [Multiset.map_add, Multiset.map_map]
    change P.map Prod.fst + L.map id = _
    rwa [Multiset.map_id]
  refine ⟨f,?_,?_,?_⟩
  · rw [top,hp]
    exact Multiset.sub_add_inter A B
  · rw [bottom,hp,Multiset.inter_comm]
    exact Multiset.sub_add_inter B A
  · change (A - B + (B - A)).map fixedPair + (P + L.map fixedPair) +
      (P + L.map fixedPair).map opposite = _
    have ho : opposite ∘ fixedPair = fixedPair := by funext x; simp [fixedPair,opposite]
    rw [h,hd,Multiset.map_add opposite, Multiset.map_map,ho,
      Multiset.map_add fixedPair _ L, Multiset.map_add fixedPair _ L]
    ac_rfl

end ClassicalFPP.SectionFive.CartanData
