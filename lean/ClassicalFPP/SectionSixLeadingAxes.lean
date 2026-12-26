import ClassicalFPP.SectionSixOrientedBasis
import ClassicalFPP.SectionSixFirstFlag

/-! The joint Cartan and nilpotent action on the defining flags. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {H : LieSubalgebra ℂ L} [LieRing.IsNilpotent H] {H₀ : H}
  {Γ : L →ₗ⁅ℂ⁆ Module.End ℂ V}

variable {s δ n : ℕ} {e : Fin s → Dual ℂ H} {neg : Bool}

namespace OrthogonalWeightBasis

variable (B : OrthogonalWeightBasis Γ e δ neg) (ord : RowOrder H₀ e)

/-- In odd dimension the invariant flag of isotropic subspaces is
followed by its orthogonal complement of codimension s. -/
def leading (m : ℕ) : V :=
  if h : m < s then B.b (.inl ⟨m, h⟩)
  else if hδ : 0 < δ then B.b (.inr (.inr ⟨0, hδ⟩)) else 0

omit [LieRing.IsNilpotent H] in
theorem leading_at (i : Fin s) : B.leading i.val = B.b (.inl i) := by
  rw [leading, dif_pos i.isLt]

theorem axisValue_eq (x : Fin s → ℂ) (i : Fin s) : axisValue x i.val = x i := by
  simp [axisValue, ← Fin.ext_iff]

theorem axisValue_zero (x : Fin s → ℂ) (m : ℕ) (hm : s ≤ m) : axisValue x m = 0 :=
  Finset.sum_eq_zero fun i _ ↦ if_neg (by omega)

omit [LieRing.IsNilpotent H] in
theorem leading_diagonal (T : H) (m : ℕ) : Γ T.val (B.leading m) =
    axisValue (fun i ↦ (endSign δ neg i : ℂ) * e i T) m • B.leading m := by
  by_cases hm : m < s
  · let i : Fin s := ⟨m, hm⟩
    rw [show m = i.val from rfl, leading_at, axisValue_eq]
    exact B.diagonal T _
  rw [axisValue_zero _ _ (by omega), zero_smul, leading, dif_neg hm]
  split_ifs
  · rw [B.diagonal, orientedValue, zero_smul]
  exact map_zero _

include ord in
theorem leading_upper (Y : positiveRootSubalgebra H H₀) (m : ℕ) :
    Γ Y.val (B.leading m) ∈ Submodule.span ℂ (B.leading '' {i | i < m}) := by
  by_cases hm : m < s
  · let i : Fin s := ⟨m, hm⟩
    have hv : B.leading m = B.b (.inl i) := B.leading_at i
    rw [hv]
    refine Submodule.span_mono ?_ (B.upper ord Y i)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j.val, hj, B.leading_at j⟩
  rw [leading, dif_neg hm]
  by_cases hd : 0 < δ
  · rw [dif_pos hd]
    refine Submodule.span_mono ?_ (B.unpaired ord Y _)
    rintro _ ⟨j, rfl⟩
    exact ⟨j.val, show j.val < m by omega, B.leading_at j⟩
  rw [dif_neg hd, map_zero]
  exact Submodule.zero_mem _

include ord in
theorem leading_zero (Y : positiveRootSubalgebra H H₀) : Γ Y.val (B.leading 0) = 0 := by
  have h := B.leading_upper ord Y 0
  simpa using h

end OrthogonalWeightBasis

namespace IntegralDatum
variable {R : IntegralDatum} {ρ : L →ₗ⁅ℂ⁆ Module.End ℂ R.SmallSpace}
  {v : Fin n → (Fin R.f → ℂ)} {B : OrthogonalWeightBasis ρ e δ neg}

/-- The prescribed planes precede the chosen isotropic real pairs.
In even dimension a further signed axis can occur only in the latter
part of the flag. -/
structure Aligned (B : OrthogonalWeightBasis ρ e δ neg) (v : Fin n → (Fin R.f → ℂ)) : Prop where
  planes : ∀ i, R.isotropicBasis i = B.leading i.val
  lines : ∀ i, R.includeLines (v i) = B.leading (R.r + i.val)

omit [LieRing.IsNilpotent H] in
theorem Aligned.cartan (h : Aligned B v) (hs : R.r ≤ s) (he : δ = 0 → R.r < s) (T : H) :
    PlaneFlag (ρ T.val) (R.planeValues fun i ↦ e i T) ∧
    LineFlag (ρ T.val) v (R.lineValues n (fun i ↦ e i T) δ neg) := by
  constructor
  · intro i
    let j : Fin s := ⟨i.val, by omega⟩
    have hh : endSign δ neg j = 1 := by
      rw [endSign, if_neg (by dsimp [j]; omega)]
    rw [h.planes, B.leading_diagonal, planeValues, show i.val = j.val from rfl,
      OrthogonalWeightBasis.axisValue_eq, OrthogonalWeightBasis.axisValue_eq, hh]
    simp
  · intro i
    rw [h.lines, B.leading_diagonal, lineValues, sub_self]
    exact Submodule.zero_mem _

theorem Aligned.positive (h : Aligned B v) (ord : RowOrder H₀ e)
    (Y : positiveRootSubalgebra H H₀) :
    PlaneFlag (ρ Y.val) 0 ∧ LineFlag (ρ Y.val) v 0 := by
  constructor
  · intro i
    simp only [Pi.zero_apply, zero_smul, sub_zero]
    rw [h.planes]
    refine Submodule.span_mono ?_ (B.leading_upper ord Y i.val)
    rintro _ ⟨m, hm, rfl⟩
    change m < i.val at hm
    exact ⟨⟨m, by omega⟩, hm, h.planes _⟩
  · intro i
    simp only [Pi.zero_apply, zero_smul, sub_zero]
    rw [h.lines]
    refine Submodule.span_mono ?_ (B.leading_upper ord Y (R.r + i.val))
    rintro _ ⟨m, hm, rfl⟩
    change m < R.r + i.val at hm
    by_cases hp : m < R.r
    · exact .inl ⟨⟨m, hp⟩, h.planes _⟩
    let j : Fin n := ⟨m - R.r, by omega⟩
    refine .inr ⟨j, show j ≠ i from Fin.ne_of_lt (show m - R.r < i.val by omega), ?_⟩
    rw [Function.comp_apply, h.lines]
    exact congrArg B.leading (Nat.add_sub_of_le (le_of_not_gt hp))

end IntegralDatum
end ClassicalFPP.SectionSix
