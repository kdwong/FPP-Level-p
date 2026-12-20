import ClassicalFPP.SectionFourMovingBlockParabolic
import ClassicalFPP.SectionFourLemma47CompactProduct

/-! Real symplectic flag parabolics for the moving lines. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {r s : ℕ} (hs : 2 * s ≤ r)

local notation "Sp" => Matrix.symplecticGroup (Fin r) ℝ
local notation "sp" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "C" => centralRealCartanChange s hs
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "d" E => (centralMovingLineSplitFunctions hs E).val
local notation "w" d₀ => OrdinaryInduction.splitDiagonalWeights (R := ℝ) d₀

/-- The original real symplectic subgroup preserving the flag of a
split diagonal in the mixed Cartan coordinates. -/
def centralRealSplitFlagParabolic (x : Fin r → ℝ) : Subgroup Sp :=
  (symplecticSplitFlagParabolic x).comap (MulAut.conj ((C)⁻¹)).toMonoidHom

/-- The flag parabolic for the grading that assigns one to each moving
line and zero to the remaining factors. -/
abbrev centralMovingLineParabolicGroup (E : Finset Line) : Subgroup Sp :=
  centralRealSplitFlagParabolic hs (d E)

theorem centralRealSplitFlagParabolic_mem (x : Fin r → ℝ) (A : Sp) :
    A ∈ centralRealSplitFlagParabolic hs x ↔
      (((C)⁻¹).val * A.val * (C).val).BlockTriangular (fun i ↦ -(w x) i) := by
  change (((C)⁻¹).val * A.val * (((C)⁻¹)⁻¹).val).BlockTriangular (fun i ↦ -(w x) i) ↔ _
  rw [inv_inv]

/-- The Lie algebra of the split flag has the same block-triangular
condition on real infinitesimal matrices in the mixed frame. -/
theorem centralSplitParabolic_realMatrix (x : Fin r → ℝ) (X : sp) :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈
      (lemma47SplitParabolicMatrixLie (S := ℂ) x).comap (centralRealSplitCoordinates s hs).toLieHom ↔
      (((C)⁻¹).val * X.val * (C).val).BlockTriangular (fun i ↦ -(w x) i) := by
  change ((centralRealSplitCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] X)).val).BlockTriangular
    (fun i ↦ -(w x) i) ↔ _
  rw [centralRealSplitCoordinates_matrix, symplecticComplexification_tmul, one_smul]
  change (((C)⁻¹).val.map (algebraMap ℝ ℂ) * X.val.map (algebraMap ℝ ℂ) *
      (C).val.map (algebraMap ℝ ℂ)).BlockTriangular (fun i ↦ -(w x) i) ↔ _
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  constructor
  · intro h i j hij
    exact (RingHom.injective (algebraMap ℝ ℂ)) (by
      simpa only [Matrix.map_apply, map_zero] using h hij)
  · intro h i j hij
    simpa only [Matrix.map_apply, map_zero] using
      congrArg (algebraMap ℝ ℂ) (h hij)

theorem centralMovingLineParabolic_realMatrix (E : Finset Line) (X : sp) :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ centralMovingLineParabolic hs E ↔
      (((C)⁻¹).val * X.val * (C).val).BlockTriangular (fun i ↦ -(w (d E)) i) :=
  centralSplitParabolic_realMatrix hs (d E) X

/-- A split flag is contained in a second flag whenever every strict
comparison defining a vanishing condition for the second flag also
defines a vanishing condition for the first. -/
theorem centralRealSplitFlagParabolic_le_of_signedComparisons
    (x y : Fin r → ℝ)
    (hxy : ∀ i j, (w y) i < (w y) j → (w x) i < (w x) j) :
    centralRealSplitFlagParabolic hs x ≤ centralRealSplitFlagParabolic hs y := by
  intro A hA
  rw [centralRealSplitFlagParabolic_mem]
  intro i j hij
  exact (centralRealSplitFlagParabolic_mem hs x A).mp hA
    (neg_lt_neg (hxy i j (neg_lt_neg_iff.mp hij)))

private def signedMovingCutoff (h x : ℝ) : ℝ :=
  if h ≤ x then 1 else if x ≤ -h then -1 else 0

private theorem signedMovingCutoff_mono (h : ℝ) : Monotone (signedMovingCutoff h) := by
  intro x y hxy
  unfold signedMovingCutoff
  split_ifs <;> linarith

private theorem splitDiagonalWeights_cutoff (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ℝ) (hh : 0 < h) (i : Fin r ⊕ Fin r) :
    (w (fun j ↦ if h ≤ x j then 1 else 0)) i = signedMovingCutoff h ((w x) i) := by
  cases i with
  | inl i =>
    have hn : ¬x i ≤ -h := by linarith [hx i]
    simp [OrdinaryInduction.splitDiagonalWeights, signedMovingCutoff, hn]
  | inr i =>
    have hn : ¬h ≤ -x i := by linarith [hx i]
    by_cases hi : h ≤ x i
    · have hp : -x i ≤ -h := neg_le_neg hi
      simp [OrdinaryInduction.splitDiagonalWeights, signedMovingCutoff, hn, hp, hi]
    · have hp : ¬ -x i ≤ -h := fun h ↦ hi (neg_le_neg_iff.mp h)
      simp [OrdinaryInduction.splitDiagonalWeights, signedMovingCutoff, hn, hp, hi]

/-- A strict comparison of the signed moving grades implies the same
strict comparison in the original nonnegative row. -/
theorem centralMovingLine_signed_lt_of_cutoff
    (E : Finset Line) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) (h : ℝ) (hh : 0 < h)
    (hE : (d E) = fun i ↦ if h ≤ x i then 1 else 0)
    (i j : Fin r ⊕ Fin r) (hij : (w (d E)) i < (w (d E)) j) : (w x) i < (w x) j := by
  have hcut : signedMovingCutoff h ((w x) i) < signedMovingCutoff h ((w x) j) := by
    rw [← splitDiagonalWeights_cutoff x hx h hh, ← splitDiagonalWeights_cutoff x hx h hh, ← hE]
    exact hij
  exact lt_of_not_ge (fun hge ↦ (not_le_of_gt hcut) (signedMovingCutoff_mono h hge))

/-- For a nonnegative split row, retaining its coordinates at or above
a positive threshold gives the coarser flag of the moving lines. -/
theorem centralRealSplitFlagParabolic_le_moving
    (E : Finset Line) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) (h : ℝ) (hh : 0 < h)
    (hE : (d E) = fun i ↦ if h ≤ x i then 1 else 0) :
    centralRealSplitFlagParabolic hs x ≤ centralMovingLineParabolicGroup hs E :=
  centralRealSplitFlagParabolic_le_of_signedComparisons hs x (d E)
    (centralMovingLine_signed_lt_of_cutoff hs E x hx h hh hE)

/-- A common nonnegative increment on all coordinates above a positive
threshold preserves every strict comparison between the signed split weights.
Consequently the corresponding real flag is constant along this ray. -/
theorem centralRealSplitFlagParabolic_eq_of_movingLineAddition
    (E : Finset Line) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ℝ) (hh : 0 < h) (hE : (d E) = fun i ↦ if h ≤ x i then 1 else 0)
    (v : ℝ) (hv : 0 ≤ v) :
    centralRealSplitFlagParabolic hs (fun i ↦ x i + v * (d E) i) =
      centralRealSplitFlagParabolic hs x := by
  have hw (i : Fin r ⊕ Fin r) :
      (w (fun i ↦ x i + v * (d E) i)) i =
        (w x) i + v * signedMovingCutoff h ((w x) i) := by
    rw [← splitDiagonalWeights_cutoff x hx h hh, ← hE]
    cases i with
    | inl i => simp [OrdinaryInduction.splitDiagonalWeights]
    | inr i =>
      simp [OrdinaryInduction.splitDiagonalWeights]
      ring
  let f := fun a : ℝ ↦ a + v * signedMovingCutoff h a
  have hf : StrictMono f := by
    intro a b hab
    exact add_lt_add_of_lt_of_le hab (mul_le_mul_of_nonneg_left
      (signedMovingCutoff_mono h hab.le) hv)
  ext A
  rw [centralRealSplitFlagParabolic_mem, centralRealSplitFlagParabolic_mem]
  have hc (i j : Fin r ⊕ Fin r) :
      -(w (fun i ↦ x i + v * (d E) i)) j < -(w (fun i ↦ x i + v * (d E) i)) i ↔
        -(w x) j < -(w x) i := by
    rw [hw, hw, neg_lt_neg_iff, neg_lt_neg_iff]
    exact hf.lt_iff_lt
  exact ⟨fun hA i j hij ↦ hA ((hc i j).mpr hij),
    fun hA i j hij ↦ hA ((hc i j).mp hij)⟩

/-- If the plane exponents lie below the cutoff, the indicator of the
selected ordinary lines is the cutoff of the full signed-row data on
the positive axes. -/
theorem centralMovingLineSplitFunctions_eq_cutoff_of_plane_bound
    (x : Fin (r - s) → ℝ) (h : ℝ) (hplane : ∀ q : Fin (r - s), q.val < s → x q < h) :
    (d ((Finset.univ : Finset Line).filter fun q ↦ h ≤ x q.val)) =
      fun i ↦ if h ≤ x (centralSplitAxis s hs i) then 1 else 0 := by
  funext i
  let q := centralSplitAxis s hs i
  change (if q ∈ ((Finset.univ : Finset Line).filter (fun q ↦ h ≤ x q.val)).map
    ⟨Subtype.val, Subtype.val_injective⟩ then 1 else 0) = (if h ≤ x q then 1 else 0)
  have he : q ∈ ((Finset.univ : Finset Line).filter (fun q ↦ h ≤ x q.val)).map
      ⟨Subtype.val, Subtype.val_injective⟩ ↔ h ≤ x q := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, haq⟩
      change a.val = q at haq
      exact haq ▸ ha
    · intro hq
      have hs' : s ≤ q.val := Nat.le_of_not_gt (fun hp ↦ (not_le_of_gt (hplane q hp)) hq)
      exact ⟨⟨q, hs'⟩, hq, rfl⟩
  exact if_congr he rfl rfl

/-- For the split row constant on each discrete plane, the cut at a
positive threshold selects exactly the ordinary lines above it if the
plane exponents lie below the threshold. -/
theorem centralRealSplitFlagParabolic_le_moving_of_plane_bound
    (x : Fin (r - s) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ℝ) (hh : 0 < h) (hplane : ∀ q : Fin (r - s), q.val < s → x q < h) :
    centralRealSplitFlagParabolic hs ((centralSplitFunctionEquiv s hs).symm x).val ≤
      centralMovingLineParabolicGroup hs ((Finset.univ : Finset Line).filter (fun q ↦ h ≤ x q.val)) :=
  centralRealSplitFlagParabolic_le_moving hs _ _ (fun i ↦ hx (centralSplitAxis s hs i)) h hh
    (centralMovingLineSplitFunctions_eq_cutoff_of_plane_bound hs x h hplane)

end ClassicalFPP.SectionFour
