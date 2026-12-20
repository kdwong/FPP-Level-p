import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourOriginalPieriTheorem
import ClassicalFPP.SectionFourCentralDuality

/-! The ambient dominance and horizontal-strip occurrence in Proposition 4.5. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The detecting weight `(1^(s+j-1), 0^b, (-1)^(s+1))` on the central factor. -/
def signDetectingWeight {r : ℕ} (s j b : ℕ) (k : Fin r) : ℤ :=
  if k.val < s + j - 1 then 1 else if k.val < s + j - 1 + b then 0 else -1

theorem signDetectingWeight_antitone {r : ℕ} (s j b : ℕ) :
    Antitone (signDetectingWeight (r := r) s j b) := by
  intro i k hik
  change i.val ≤ k.val at hik
  unfold signDetectingWeight
  split_ifs <;> omega

/-- In the orientation in which there are `s+j` entries equal to one, the
two removed boxes lie in rows `s+j` and `s+j+b`, counted from one. These
rows coincide when `b=0`. -/
theorem signDetectingWeight_loweredPair {r s j b : ℕ}
    (η : Fin r → ℤ) (hform : ∀ k, η k =
      if k.val < s + j then 1 else if k.val < s + j + b then 0 else -1)
    (i k : Fin r) (hi : i.val + 1 = s + j) (hk : k.val + 1 = s + j + b) :
    loweredPair η i k = signDetectingWeight s j b := by
  ext a
  simp only [loweredPair, hform, signDetectingWeight]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- Replacing the central interval by a dominant weight in `[-1,1]`, and
restoring its determinant shift, preserves ambient dominance. -/
theorem central_replacement_antitone {n : ℕ} (μ ν : Fin n → ℤ)
    (hμ : Antitone μ) (η : Fin (centralRank μ) → ℤ) (hη : Antitone η)
    (hηbounds : ∀ a, -1 ≤ η a ∧ η a ≤ 1)
    (hcentral : ∀ a, centralWeight μ a + (ν (centralIndex μ a) - μ (centralIndex μ a)) = η a)
    (houtside : ∀ a, a.val < (positiveIndices μ).card ∨
      n - (negativeIndices μ).card ≤ a.val → ν a = μ a)
    (hupper : ∀ a : Fin n, a.val + 1 = (positiveIndices μ).card →
      ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 1 ≤ μ a)
    (hlower : ∀ a : Fin n, a.val = n - (negativeIndices μ).card →
      μ a ≤ ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - 1) :
    Antitone ν := by
  let P := (positiveIndices μ).card
  let Q := (negativeIndices μ).card
  let κ : ℤ := (P : ℤ) - Q
  have hcounts : P + Q ≤ n := exterior_counts_le μ
  have hP (a : Fin n) (ha : a.val < P) : κ + 1 ≤ μ a := by
    let z : Fin n := ⟨P - 1, by omega⟩
    exact (hupper z (by change P - 1 + 1 = P; omega)).trans
      (hμ (show a ≤ z by change a.val ≤ P - 1; omega))
  have hQ (a : Fin n) (ha : n - Q ≤ a.val) : μ a ≤ κ - 1 := by
    let z : Fin n := ⟨n - Q, by omega⟩
    exact (hμ (show z ≤ a from ha)).trans (hlower z rfl)
  have hmiddle (a : Fin n) (ha : P ≤ a.val) (ha' : a.val < n - Q) :
      ∃ i : Fin (centralRank μ), i.val = a.val - P ∧ ν a = η i + κ := by
    let i : Fin (centralRank μ) := ⟨a.val - P, by change a.val - P < n - P - Q; omega⟩
    have hi : centralIndex μ i = a := by
      apply Fin.ext
      change P + (a.val - P) = a.val
      omega
    refine ⟨i, rfl, ?_⟩
    have he := hcentral i
    rw [centralWeight, hi] at he
    change μ a - κ + (ν a - μ a) = η i at he
    omega
  intro a d had
  have had' : a.val ≤ d.val := had
  by_cases ha : a.val < P
  · rw [houtside a (Or.inl ha)]
    by_cases hd : d.val < P ∨ n - Q ≤ d.val
    · rw [houtside d hd]
      exact hμ had
    · obtain ⟨i, _, hi⟩ := hmiddle d (by omega) (by omega)
      rw [hi]
      linarith [(hηbounds i).2, hP a ha]
  · by_cases ha' : n - Q ≤ a.val
    · rw [houtside a (Or.inr ha'), houtside d (Or.inr (ha'.trans had'))]
      exact hμ had
    · obtain ⟨i, hi, hi'⟩ := hmiddle a (by omega) (by omega)
      rw [hi']
      by_cases hd : n - Q ≤ d.val
      · rw [houtside d (Or.inr hd)]
        linarith [(hηbounds i).1, hQ d hd]
      · obtain ⟨k, hk, hk'⟩ := hmiddle d (by omega) (by omega)
        rw [hk']
        exact add_le_add_left (hη (show i ≤ k by change i.val ≤ k.val; omega)) κ

/-- The two central rows give a dominant ambient weight. If the rows
are distinct, the removed boxes occupy distinct columns. -/
theorem sign_ambient_lowering {n s j b : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hj : 0 < j) (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ k, centralWeight μ k =
      if k.val < s + j then 1 else if k.val < s + j + b then 0 else -1)
    (hupper : ∀ a : Fin n, a.val + 1 = (positiveIndices μ).card →
      ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 1 ≤ μ a)
    (hlower : ∀ a : Fin n, a.val = n - (negativeIndices μ).card →
      μ a ≤ ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - 1) :
    ∃ i k : Fin (centralRank μ), i.val + 1 = s + j ∧ k.val + 1 = s + j + b ∧
      Antitone (loweredPair μ (centralIndex μ i) (centralIndex μ k)) ∧
      (i < k → μ (centralIndex μ k) < μ (centralIndex μ i)) ∧
      ∀ a, centralWeight μ a +
        (loweredPair μ (centralIndex μ i) (centralIndex μ k) (centralIndex μ a) -
          μ (centralIndex μ a)) = signDetectingWeight s j b a := by
  let i : Fin (centralRank μ) := ⟨s + j - 1, by omega⟩
  let k : Fin (centralRank μ) := ⟨s + j + b - 1, by omega⟩
  have hi : i.val + 1 = s + j := by change s + j - 1 + 1 = _; omega
  have hk : k.val + 1 = s + j + b := by change s + j + b - 1 + 1 = _; omega
  have hinj : Function.Injective (centralIndex μ) := by
    intro a d he
    apply Fin.ext
    have he' := congrArg Fin.val he
    change (positiveIndices μ).card + a.val = (positiveIndices μ).card + d.val at he'
    omega
  have hshift (a : Fin (centralRank μ)) : centralWeight μ a +
      (loweredPair μ (centralIndex μ i) (centralIndex μ k) (centralIndex μ a) -
        μ (centralIndex μ a)) = signDetectingWeight s j b a := by
    rw [← signDetectingWeight_loweredPair (centralWeight μ) hform i k hi hk]
    simp only [loweredPair, hinj.eq_iff]
    ring
  refine ⟨i, k, hi, hk, central_replacement_antitone μ _ hμ _
    (signDetectingWeight_antitone s j b) (fun a ↦ ?_) hshift ?_ hupper hlower, ?_, hshift⟩
  · unfold signDetectingWeight
    split_ifs <;> omega
  · intro a ha
    have hne (l : Fin (centralRank μ)) : a ≠ centralIndex μ l := by
      intro he
      have he' := congrArg Fin.val he
      change a.val = (positiveIndices μ).card + l.val at he'
      have hl := l.isLt
      unfold centralRank at hl
      have hcount := exterior_counts_le μ
      omega
    simp only [loweredPair, if_neg (hne i), if_neg (hne k), sub_zero]
  · intro hik
    change i.val < k.val at hik
    have hu : centralWeight μ i = 1 := by rw [hform, if_pos (by omega)]
    have hv : centralWeight μ k = 0 := by rw [hform, if_neg (by omega), if_pos (by omega)]
    unfold centralWeight at hu hv
    omega

private theorem symmetric_singleAction_cube_zero {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (hab : a ≠ b) (B : symmetricMatrices I) :
    (symmetricMatrixAction (Matrix.single a b 1) ^ 3) B = 0 := by
  let E : Matrix I I ℂ := Matrix.single a b 1
  have hE : E * E = 0 := by
    simp [E, Matrix.single_mul_single_of_ne, Ne.symm hab]
  have hEt : E.transpose * E.transpose = 0 := by
    rw [← Matrix.transpose_mul, hE, Matrix.transpose_zero]
  apply Subtype.ext
  simp only [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Module.End.mul_apply, Submodule.coe_zero]
  change E * (E * (E * B.val + B.val * E.transpose) +
      (E * B.val + B.val * E.transpose) * E.transpose) +
      (E * (E * B.val + B.val * E.transpose) +
        (E * B.val + B.val * E.transpose) * E.transpose) * E.transpose = 0
  calc
    _ = E * (E * E) * B.val + (E * E) * B.val * E.transpose +
        (E * E) * B.val * E.transpose + (E * E) * B.val * E.transpose +
        E * B.val * (E.transpose * E.transpose) + E * B.val * (E.transpose * E.transpose) +
        E * B.val * (E.transpose * E.transpose) + B.val * E.transpose *
          (E.transpose * E.transpose) := by noncomm_ring
    _ = 0 := by rw [hE, hEt]; simp

private theorem dual_symmetric_singleAction_cube_zero {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (hab : a ≠ b) (B : symmetricMatrices I) :
    (dualSymmetricMatrixAction (Matrix.single a b 1) ^ 3) B = 0 := by
  have h := symmetric_singleAction_cube_zero b a hab.symm B
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two] at h ⊢
  simp only [dualSymmetricMatrixAction, Matrix.transpose_single, Module.End.mul_apply,
    LinearMap.neg_apply, map_neg, neg_neg, neg_eq_zero] at h ⊢
  exact h

private theorem loweredSameRow_symmetric_pieri_conditions {n : ℕ}
    (μ : Fin (n + 1) → ℤ) (i : Fin (n + 1))
    (hdom : Antitone (loweredPair μ i i)) :
    DualSymmetricPieriConditions μ (loweredPair μ i i) (symmetricRoot i i) := by
  refine ⟨symmetricRoot_ne_zero i i, loweredPair_symmetric_weight μ i i, fun a ↦ ?_⟩
  have hab : a.castSucc < a.succ := Fin.castSucc_lt_succ
  by_cases ha : a.castSucc = i
  · have hb : a.succ ≠ i := hab.ne.symm.imp (ha ▸ id)
    have hd := hdom hab.le
    simp only [loweredPair, ha, hb, if_false, if_true, sub_zero] at hd
    have hp : 3 ≤ (μ a.castSucc - μ a.succ).toNat + 1 := by rw [ha]; omega
    exact Module.End.pow_map_zero_of_le hp
      (dual_symmetric_singleAction_cube_zero _ _ hab.ne _)
  · have hz : (dualSymmetricMatrixAction (Matrix.single a.castSucc a.succ 1) ^ 1)
        (symmetricRoot i i) = 0 := by
      rw [pow_one]
      exact dual_symmetric_singleAction_zero a.castSucc a.succ i i ha ha
    exact Module.End.pow_map_zero_of_le (Nat.succ_le_succ (Nat.zero_le _)) hz

section OriginalOccurrence

variable {n : ℕ}
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "C" => originalNativeSymplecticMatrixCoordinates (n + 1)
local instance : Module.Free ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)) :=
  Module.Free.of_divisionRing ℂ _
local instance : Module.Flat ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)) :=
  Module.Flat.of_free

/-- Removal of two boxes in one row of the original compact highest
weight, provided the resulting weight is dominant. -/
theorem original_loweredSameRow_neighbor
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (i : Fin (n + 1))
    (hdom : Antitone (loweredPair μ i i))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun k ↦ (μ k : ℂ))))
    (hτ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun k ↦ (loweredPair μ i i k : ℂ)))) :
    (originalNativeCompactWeightData (n + 1)).IsNeighbor δ τ := by
  let _ := (P).adjoint
  obtain ⟨d, ⟨f, hf⟩, _⟩ :=
    exists_symplecticNativeLowerCoaction C D (compactCoordinateAlgebraicPointsSeparate (n + 1))
  have hw : MatrixWeightRootConditions (originalCompactMatrixAction (n + 1) d)
      μ (loweredPair μ i i) (symmetricRoot i i) := by
    rw [originalLowerCoaction_matrixAction (n + 1) d f hf]
    simpa only [MatrixWeightRootConditions, DualSymmetricPieriConditions,
      dualSymmetricMatrixLieHom_apply] using loweredSameRow_symmetric_pieri_conditions μ i hdom
  have hocc := original_rational_tensor_occurrence n δ τ d μ (loweredPair μ i i)
    hμ hdom hδ hτ (symmetricRoot i i) hw
  have hinj : Function.Injective f.toLinearMap := by
    rw [hf]
    exact symplecticNativeLower_injective C D
  exact isNeighbor_of_noncompact_injection D d f hinj δ τ hocc

private theorem raisedSameRow_symmetric_pieri_conditions
    (μ : Fin (n + 1) → ℤ) (i : Fin (n + 1))
    (hdom : Antitone (raisedPair μ i i)) :
    SymmetricPieriConditions μ (raisedPair μ i i) (symmetricRoot i i) := by
  refine ⟨symmetricRoot_ne_zero i i, raisedPair_symmetric_weight μ i i, fun a ↦ ?_⟩
  have hab : a.castSucc < a.succ := Fin.castSucc_lt_succ
  by_cases hb : a.succ = i
  · have ha : a.castSucc ≠ i := hab.ne.imp (hb ▸ id)
    have hd := hdom hab.le
    simp only [raisedPair, ha, hb, if_false, if_true, add_zero] at hd
    have hp : 3 ≤ (μ a.castSucc - μ a.succ).toNat + 1 := by rw [hb]; omega
    exact Module.End.pow_map_zero_of_le hp (symmetric_singleAction_cube_zero _ _ hab.ne _)
  · have hz : (symmetricMatrixAction (Matrix.single a.castSucc a.succ 1) ^ 1)
        (symmetricRoot i i) = 0 := by
      rw [pow_one]
      exact symmetric_singleAction_zero a.castSucc a.succ i i hb hb
    exact Module.End.pow_map_zero_of_le (Nat.succ_le_succ (Nat.zero_le _)) hz

/-- The corresponding one-row occurrence in the other noncompact summand. -/
theorem original_raisedSameRow_neighbor
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (i : Fin (n + 1))
    (hdom : Antitone (raisedPair μ i i))
    (hδ : (D).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun k ↦ (μ k : ℂ))))
    (hτ : (D).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun k ↦ (raisedPair μ i i k : ℂ)))) :
    (D).IsNeighbor δ τ := by
  let _ := (P).adjoint
  obtain ⟨d, ⟨f, hf⟩, _⟩ :=
    exists_symplecticNativeUpperCoaction C D (compactCoordinateAlgebraicPointsSeparate (n + 1))
  have hw : MatrixWeightRootConditions (originalCompactMatrixAction (n + 1) d)
      μ (raisedPair μ i i) (symmetricRoot i i) := by
    rw [originalUpperCoaction_matrixAction (n + 1) d f hf]
    exact raisedSameRow_symmetric_pieri_conditions μ i hdom
  have hocc := original_rational_tensor_occurrence n δ τ d μ (raisedPair μ i i)
    hμ hdom hδ hτ (symmetricRoot i i) hw
  have hinj : Function.Injective f.toLinearMap := by
    rw [hf]
    exact symplecticNativeUpper_injective C D
  exact isNeighbor_of_noncompact_injection D d f hinj δ τ hocc

/-- For the specified ambient highest weights, both the one-row and
the two-row removals in the sign-character case occur on the original
first noncompact level. -/
theorem sign_ambient_loweredPair_neighbor
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (i k : Fin (n + 1)) (hik : i ≤ k)
    (hstrip : i < k → μ k < μ i) (hdom : Antitone (loweredPair μ i k))
    (hδ : (D).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun a ↦ (μ a : ℂ))))
    (hτ : (D).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun a ↦ (loweredPair μ i k a : ℂ)))) :
    (D).IsNeighbor δ τ := by
  rcases eq_or_lt_of_le hik with rfl | h
  · exact original_loweredSameRow_neighbor δ τ μ hμ i hdom hδ hτ
  · exact original_loweredPair_neighbor_unconditional δ τ μ hμ i k h (hstrip h) hdom hδ hτ

/-- The raised form of the horizontal-strip occurrence after duality. -/
theorem sign_ambient_raisedPair_neighbor
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (i k : Fin (n + 1)) (hik : i ≤ k)
    (hstrip : i < k → μ k < μ i) (hdom : Antitone (raisedPair μ i k))
    (hδ : (D).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun a ↦ (μ a : ℂ))))
    (hτ : (D).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun a ↦ (raisedPair μ i k a : ℂ)))) :
    (D).IsNeighbor δ τ := by
  rcases eq_or_lt_of_le hik with rfl | h
  · exact original_raisedSameRow_neighbor δ τ μ hμ i hdom hδ hτ
  · exact original_raisedPair_neighbor_unconditional δ τ μ hμ i k h (hstrip h) hdom hδ hτ

theorem dualWeight_loweredPair_dualWeight (μ : Fin (n + 1) → ℤ)
    (i k : Fin (n + 1)) :
    dualWeight (loweredPair (dualWeight μ) i k) = raisedPair μ k.rev i.rev := by
  ext a
  simp only [dualWeight, loweredPair, raisedPair, Fin.rev_rev,
    show (a.rev = i ↔ a = i.rev) from ⟨fun h ↦ by rw [← h, Fin.rev_rev],
      fun h ↦ by rw [h, Fin.rev_rev]⟩,
    show (a.rev = k ↔ a = k.rev) from ⟨fun h ↦ by rw [← h, Fin.rev_rev],
      fun h ↦ by rw [h, Fin.rev_rev]⟩]
  ring

/-- The ambient dominance and tensor occurrence condition for the sign
case. `τ₀` is the detecting weight on the oriented central factor. The
determinant shift is restored on the central interval, preserving the
exterior entries. -/
def SignAmbientOccurrence (μ : Fin (n + 1) → ℤ)
    (η τ₀ : Fin (centralRank μ) → ℤ) : Prop :=
  ∃ ν : Fin (n + 1) → ℤ, Antitone ν ∧
    (∀ a, a.val < (positiveIndices μ).card ∨ n + 1 - (negativeIndices μ).card ≤ a.val →
      ν a = μ a) ∧
    ((η = centralWeight μ ∧ ∀ a, centralWeight μ a +
      (ν (centralIndex μ a) - μ (centralIndex μ a)) = τ₀ a) ∨
    (η = dualWeight (centralWeight μ) ∧ ∀ a, dualWeight (centralWeight μ) a -
      (ν (centralIndex μ a.rev) - μ (centralIndex μ a.rev)) = τ₀ a)) ∧
    ∀ δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
      (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun a ↦ (μ a : ℂ))) →
      (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun a ↦ (ν a : ℂ))) →
      (D).IsNeighbor δ τ

private theorem centralIndex_lt_iff (μ : Fin (n + 1) → ℤ)
    (a d : Fin (centralRank μ)) : centralIndex μ a < centralIndex μ d ↔ a < d := by
  change (positiveIndices μ).card + a.val < (positiveIndices μ).card + d.val ↔ a.val < d.val
  omega

private theorem outside_ne_centralIndex (μ : Fin (n + 1) → ℤ)
    (a : Fin (n + 1)) (d : Fin (centralRank μ))
    (ha : a.val < (positiveIndices μ).card ∨ n + 1 - (negativeIndices μ).card ≤ a.val) :
    a ≠ centralIndex μ d := by
  intro hd
  have hh := congrArg Fin.val hd
  change a.val = (positiveIndices μ).card + d.val at hh
  have hcount := exterior_counts_le μ
  have hlt := d.isLt
  unfold centralRank at hlt
  omega

private theorem centralIndex_of_dual (μ : Fin (n + 1) → ℤ) (a : Fin (centralRank μ)) :
    (centralIndex (dualWeight μ) (Fin.cast (dualWeight_centralRank μ).symm a)).rev =
      centralIndex μ a.rev := by
  apply Fin.ext
  simp only [Fin.val_rev, centralIndex, Fin.val_cast, dualWeight_positive_count]
  have hcount := exterior_counts_le μ
  have ha := a.isLt
  unfold centralRank at ha ⊢
  omega

/-- The exterior inequalities of Lemma 4.4 give the ambient condition
for any oriented central datum with a sign line. In the dual orientation
the ambient occurrence is in the opposite noncompact summand. -/
theorem sign_ambient_occurrence {s j b : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (η : Fin (centralRank μ) → ℤ) (hj : 0 < j) (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ k, η k = if k.val < s + j then 1 else if k.val < s + j + b then 0 else -1)
    (hη : η = centralWeight μ ∨ η = dualWeight (centralWeight μ))
    (hupper : ∀ a : Fin (n + 1), a.val + 1 = (positiveIndices μ).card →
      ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 1 ≤ μ a)
    (hlower : ∀ a : Fin (n + 1), a.val = n + 1 - (negativeIndices μ).card →
      μ a ≤ ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - 1) :
    SignAmbientOccurrence μ η (signDetectingWeight s j b) := by
  rcases hη with hη | hη
  · obtain ⟨i, k, hi, hk, hdom, hstrip, hshift⟩ := sign_ambient_lowering μ hμ hj hlen
      (by simpa only [hη] using hform) hupper hlower
    refine ⟨_, hdom, ?_, Or.inl ⟨hη, hshift⟩, ?_⟩
    · intro a ha
      simp only [loweredPair, if_neg (outside_ne_centralIndex μ a i ha),
        if_neg (outside_ne_centralIndex μ a k ha), sub_zero]
    · intro δ τ hδ hτ
      have hik : centralIndex μ i ≤ centralIndex μ k := by
        change (positiveIndices μ).card + i.val ≤ (positiveIndices μ).card + k.val
        omega
      exact sign_ambient_loweredPair_neighbor δ τ μ hμ _ _ hik
        (fun h ↦ hstrip ((centralIndex_lt_iff μ i k).mp h)) hdom hδ hτ
  · let m := dualWeight μ
    have hm := dualWeight_antitone μ hμ
    obtain ⟨_, hupper', hlower'⟩ := original_lemma44_compact m hm
    have hlen' : 2 * s + j + b = centralRank m := hlen.trans (dualWeight_centralRank μ).symm
    have hform' := dualWeight_original_central_normal_form μ (by simpa only [hη] using hform)
    obtain ⟨i, k, hi, hk, hdom, hstrip, hshift⟩ :=
      sign_ambient_lowering m hm hj hlen' hform' hupper' hlower'
    let ν := loweredPair m (centralIndex m i) (centralIndex m k)
    have hdual : dualWeight ν = raisedPair μ (centralIndex m k).rev (centralIndex m i).rev :=
      dualWeight_loweredPair_dualWeight μ _ _
    refine ⟨dualWeight ν, dualWeight_antitone ν hdom, ?_, Or.inr ⟨hη, ?_⟩, ?_⟩
    · intro a ha
      have ha' : a.rev.val < (positiveIndices m).card ∨
          n + 1 - (negativeIndices m).card ≤ a.rev.val := by
        dsimp only [m]
        rw [dualWeight_positive_count, dualWeight_negative_count]
        simp only [Fin.val_rev]
        have ha₀ := a.isLt
        have hcount := exterior_counts_le μ
        omega
      unfold dualWeight ν
      rw [loweredPair, if_neg (outside_ne_centralIndex m a.rev i ha'),
        if_neg (outside_ne_centralIndex m a.rev k ha'), sub_zero, sub_zero]
      simp [m, dualWeight]
    · intro a
      let d : Fin (centralRank m) := Fin.cast (dualWeight_centralRank μ).symm a
      have hd := hshift d
      have hc : centralWeight m d = dualWeight (centralWeight μ) a := by
        change centralWeight (dualWeight μ) d = _
        rw [centralWeight_dualWeight]
        simp [d]
      have hi' := centralIndex_of_dual μ a
      change (centralIndex m d).rev = centralIndex μ a.rev at hi'
      have hv : dualWeight ν (centralIndex μ a.rev) = -ν (centralIndex m d) := by
        rw [← hi', dualWeight, Fin.rev_rev]
      rw [hc] at hd
      rw [hv, ← hi']
      change dualWeight (centralWeight μ) a - (-ν (centralIndex m d) - μ (centralIndex m d).rev) = _
      change dualWeight (centralWeight μ) a + (ν (centralIndex m d) - (-μ (centralIndex m d).rev)) =
        signDetectingWeight s j b d at hd
      have hτ : signDetectingWeight s j b d = signDetectingWeight s j b a := rfl
      omega
    · intro δ τ hδ hτ
      rw [hdual] at hτ
      have hik : (centralIndex m k).rev ≤ (centralIndex m i).rev := by
        apply Fin.rev_le_rev.mpr
        change (positiveIndices m).card + i.val ≤ (positiveIndices m).card + k.val
        omega
      refine sign_ambient_raisedPair_neighbor δ τ μ hμ _ _ hik ?_
        (hdual ▸ dualWeight_antitone ν hdom) hδ hτ
      intro h
      have hh : centralIndex m i < centralIndex m k := Fin.rev_lt_rev.mp h
      exact neg_lt_neg_iff.mp (hstrip ((centralIndex_lt_iff m i k).mp hh))

/-- The same choice of central weight and inducing data furnished by
Lemma 4.4 gives the ambient weight required in the sign-character case. -/
theorem moving_sign_ambient_of_lemma44 (h44 : Lemma44Statement)
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) :
    ∃ (s j b : ℕ) (η : Fin (centralRank μ) → ℤ),
      (η = centralWeight μ ∨ η = dualWeight (centralWeight μ)) ∧
      ∃ (hη : Antitone η) (hlen : 2 * s + j + b = centralRank μ)
        (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1),
        CentralNormalInductionStatement η hη hlen hform ∧
          (0 < j → SignAmbientOccurrence μ η (signDetectingWeight s j b)) := by
  obtain ⟨⟨s, j, b, η, horient, hη, hlen, hform, hInd⟩, hupper, hlower⟩ := h44 _ μ hμ
  exact ⟨s, j, b, η, horient, hη, hlen, hform, hInd,
    fun hj ↦ sign_ambient_occurrence μ hμ η hj hlen hform horient hupper hlower⟩

end OriginalOccurrence

end ClassicalFPP.SectionFour
