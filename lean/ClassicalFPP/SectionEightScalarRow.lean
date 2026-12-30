import ClassicalFPP.SectionEightPositions
import ClassicalFPP.SectionEightWeights

/-! A full retained interval occurs precisely on a constant lowest
weight with permitted determinant exponent. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix SectionSeven

variable {n : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {t : ℤ}

local notation "S" => Sites.ofWeight m hm hp

theorem Retains.full_entry (R : Retains (S) n t) (i : Fin n) :
    R.index i = i ∧ m i = t := by
  obtain ⟨u,v,h,hpos,_⟩ := R.positions (Nat.zero_le i.val |>.trans_lt i.isLt)
  obtain ⟨h₁,h₂⟩ := hpos i
  have hi : R.index i = i := Fin.ext (by omega)
  rw [hi] at h₂
  exact ⟨hi,by omega⟩

/-- The statement includes the empty row and the single zero. -/
theorem longest_full_iff :
    Longest (S) n t ↔ -1 ≤ t ∧ t ≤ 1 ∧ (n < 2 → t = 0) ∧ ∀ i, m i = t := by
  constructor
  · intro L
    exact ⟨L.bound.1,L.bound.2,L.short,fun i ↦ (L.full_entry i).2⟩
  rintro ⟨ht,hT,hshort,he⟩
  refine ⟨⟨⟨ht,hT⟩,hshort,?_⟩,?_⟩
  · intro i hi
    refine ⟨⟨i,hi⟩,?_⟩
    simp only [Sites.ofWeight,he,block]
    omega
  intro d s R
  simpa only [Fintype.card_fin] using R.length_le

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  (C : StarCoordinates D n)

theorem StarCoordinates.scalar_on_coroot (h : ∀ i, m i = t) (α : D.h.root) :
    C.weight m (D.coroot α) = 0 := by
  obtain ⟨i,j,hij,he⟩ := C.compact_root α
  have hv := C.coroot_of_difference α hij he
  have he' (k) : C.basis k (D.coroot α) =
      (if i = k then 1 else 0) + (if j = k then -1 else 0) := by
    rw [hv,sub_eq_add_neg]
    split_ifs <;> simp
  rw [StarCoordinates.weight,pair_eval C.basis _ _ _ _ _ he']
  simp [h]

end ClassicalFPP.SectionEight
