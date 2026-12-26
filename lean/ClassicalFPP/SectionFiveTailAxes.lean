import ClassicalFPP.SectionFiveLeviFactors
import ClassicalFPP.SectionFiveCartanData

/-! Restriction to the retained compact Cartan, in either order of the rows. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option Elab.async false
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFive.TailOrder

local notation "B[" r "," t "]" => originalQuaternionicCompactCartanBasis r t

variable {p q u w r t : ℕ} {α : Weight p} {β : Weight q} {γ : Weight u} {η : Weight w}
  (o : TailOrder α β γ η)

def swapped : Bool := by cases o; exact false; exact true

def axes (hr : r ≤ u) (ht : t ≤ w) : Fin r ⊕ Fin t → Fin p ⊕ Fin q := by
  cases o
  · exact Sum.map (tailIndex hr) (tailIndex ht)
  · exact Sum.elim (Sum.inr ∘ tailIndex hr) (Sum.inl ∘ tailIndex ht)

private theorem strict {n s : ℕ} (h : s ≤ n) : StrictMono (tailIndex h) :=
  fun _ _ he ↦ Nat.add_lt_add_left he _

theorem ordered (hr : r ≤ u) (ht : t ≤ w) : RowAxes o.swapped (o.axes hr ht) := by
  cases o <;> exact ⟨_, _, strict hr, strict ht, rfl⟩

theorem rows {f : CartanData} (h : f.Rows (quaternionicContentCoordinates α β)) :
    (f.orient o.swapped).Rows (quaternionicContentCoordinates γ η) := by
  cases o
  · exact h
  · constructor
    · refine h.2.trans (Multiset.map_congr rfl fun i _ ↦ ?_)
      simp [quaternionicContentCoordinates, show sites β α = sites α β from add_comm _ _]
    · refine h.1.trans (Multiset.map_congr rfl fun i _ ↦ ?_)
      simp [quaternionicContentCoordinates, show sites β α = sites α β from add_comm _ _]

private theorem tail_range {n s : ℕ} (h : s ≤ n) (i : Fin n) :
    (∃ j, tailIndex h j = i) ↔ n - s ≤ i.val := by
  constructor
  · rintro ⟨j, rfl⟩
    exact Nat.le_add_right _ _
  · intro hi
    exact ⟨⟨i.val - (n - s), by omega⟩, Fin.ext (by dsimp [tailIndex]; omega)⟩

theorem axes_range (hγ : Antitone γ) (hη : Antitone η) (hab : zeroLength η ≤ zeroLength γ)
    (hr : r ≤ u) (ht : t ≤ w) (er : r = zeroLength γ) (et : t = retainedRank η (zeroLength γ)) :
    ∀ i, quaternionicContentCoordinates α β i ∈ retainedSet γ η ↔ i ∈ Set.range (o.axes hr ht) := by
  have left (i : Fin u) : content (sites γ η) (site γ i) ∈ retainedSet γ η ↔ u - r ≤ i.val := by
    have mem : site γ i ∈ sites γ η := Multiset.mem_add.mpr (.inl
      (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))
    rw [mem_retainedSet hγ hη hab mem]
    have := zero_iff_tail hγ i
    unfold site
    omega
  have right (i : Fin w) : content (sites γ η) (site η i) ∈ retainedSet γ η ↔ w - t ≤ i.val := by
    have mem : site η i ∈ sites γ η := Multiset.mem_add.mpr (.inr
      (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))
    rw [mem_retainedSet hγ hη hab mem, et, ← retained_iff_tail hη]
    omega
  cases o with
  | left =>
    rintro (i|i) <;> simp [quaternionicContentCoordinates, axes, Set.mem_range,
      Sum.exists, tail_range, left, right]
  | right =>
    rintro (i|i) <;> simp [quaternionicContentCoordinates, axes, Set.mem_range,
      tail_range, show sites α β = sites β α from add_comm _ _, left, right]

attribute [local irreducible] originalQuaternionicCompactCartanBasis
  originalQuaternionicCompactCartan originalQuaternionicCoordinateWeight

private theorem row_eval (a : Weight p) (b : Weight q) (i : Fin p ⊕ Fin q) :
    originalQuaternionicRowWeight p q a b (B[p,q] i) =
      Sum.elim (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) i := by
  have e := originalQuaternionicCoordinateWeight_factors p q (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ))
  exact (DFunLike.congr_fun e.symm (B[p,q] i)).trans
    (congrFun (originalQuaternionicCoordinateWeight_coordinates p q _) i)

theorem base (hr : r ≤ u) (ht : t ≤ w) :
    Restricts (o.axes hr ht) (originalQuaternionicRowWeight p q α β)
      (originalQuaternionicRowWeight r t (tailWeight γ hr) (tailWeight η ht)) := by
  cases o <;> rintro (i|i) <;> simp [row_eval, axes, tailWeight]

private theorem shift_eval (i : Fin p ⊕ Fin p) (j : Fin q ⊕ Fin q) (k : Fin p ⊕ Fin q) :
    originalQuaternionicSignedShift p q i j (B[p,q] k) = Sum.elim
      (fun a ↦ (minusculeShift 0 i a : ℂ)) (fun b ↦ (minusculeShift 0 j b : ℂ)) k := by
  have e := originalQuaternionicSignedWeight_coordinates p q 0 0 i j
  have hz : originalQuaternionicRowWeight p q 0 0 (B[p,q] k) = 0 :=
    (row_eval 0 0 k).trans (by cases k <;> simp)
  have eq := (DFunLike.congr_fun e (B[p,q] k)).trans
    (congrFun (originalQuaternionicCoordinateWeight_coordinates p q _) k)
  exact (zero_add _).symm.trans ((congrArg (· + originalQuaternionicSignedShift p q i j (B[p,q] k))
    hz.symm).trans eq)

private theorem inside {n s : ℕ} (h : s ≤ n) (i : Fin s ⊕ Fin s) (k : Fin s) :
    minusculeShift 0 (Sum.map (tailIndex h) (tailIndex h) i) (tailIndex h k) =
      minusculeShift 0 i k := by
  cases i <;> simp [minusculeShift, (strict h).injective.eq_iff]

private theorem outside {n s : ℕ} (h : s ≤ n) (i : Fin s ⊕ Fin s) (k : Fin n)
    (hk : ∀ j, tailIndex h j ≠ k) :
    minusculeShift 0 (Sum.map (tailIndex h) (tailIndex h) i) k = 0 := by
  cases i <;> simp [minusculeShift, fun j ↦ (hk j).symm]

/-- The two signed changes are zero off the retained axes. -/
theorem change (hr : r ≤ u) (ht : t ≤ w) (i : Fin r ⊕ Fin r) (j : Fin t ⊕ Fin t) :
    let d := o.shifts (Sum.map (tailIndex hr) (tailIndex hr) i)
      (Sum.map (tailIndex ht) (tailIndex ht) j)
    let Δ := originalQuaternionicSignedShift p q d.1 d.2
    Restricts (o.axes hr ht) Δ (originalQuaternionicSignedShift r t i j) ∧
      Supported (o.axes hr ht) Δ := by
  cases o <;> constructor
  all_goals
    first
    | unfold Restricts
      rintro (k|k) <;> simp [axes, shifts, shift_eval, inside]
    | unfold Supported
      rintro (k|k) hk <;> simp [axes, Set.mem_range, Sum.exists] at hk <;>
        simp [shifts, shift_eval, outside _ _ _ hk]

end ClassicalFPP.SectionFive.TailOrder
