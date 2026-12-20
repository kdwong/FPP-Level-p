import ClassicalFPP.SectionFourLemma47BlockHighestWeights
import ClassicalFPP.SectionFourLemma47BlockDominance
import ClassicalFPP.SectionFourLemma47ProductAxes

/-! Diagonal weights and highest weights in the compact product factors. -/

noncomputable section
open Matrix LieAlgebra LieModule

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "J" => Option J₀
local notation "M" => Matrix I I ℂ

/-- The residual block has label none, and each split factor has its original label. -/
def lemma47ProductBlockLabel (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1)) (i : I) : J :=
  match e.symm i with
  | .inl _ => none
  | .inr x => some x.1

private def blockAxisOrdinal (a : J₀) (h : I₀ a) : ℕ :=
  match a with
  | .inl _ => h.val
  | .inr _ => h.val

/-- The position of an axis within its own product block. -/
def lemma47ProductBlockPosition (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1)) (i : I) : ℕ :=
  match e.symm i with
  | .inl a => a.val
  | .inr a => blockAxisOrdinal a.1 a.2

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
local notation "label" => (lemma47ProductBlockLabel (n := n) (m := m) (R := R) (j := j) (b := b) e)
local notation "pos" => (lemma47ProductBlockPosition (n := n) (m := m) (R := R) (j := j) (b := b) e)

theorem lemma47ProductBlockPosition_injective_in_block (u v : I)
    (hl : label u = label v) (hp : pos u = pos v) : u = v := by
  obtain ⟨i, rfl⟩ := e.surjective u
  obtain ⟨j, rfl⟩ := e.surjective v
  simp only [lemma47ProductBlockLabel, lemma47ProductBlockPosition, Equiv.symm_apply_apply] at hl hp
  apply e.injective.eq_iff.mpr
  rcases i with i | ⟨a, i⟩ <;> rcases j with j | ⟨b, j⟩
  · exact congrArg Sum.inl (Fin.ext hp)
  · contradiction
  · contradiction
  · obtain rfl : a = b := Option.some.inj hl
    have h : i = j := by
      cases a with
      | inl _ => exact Fin.ext hp
      | inr _ => exact Fin.ext hp
    subst j
    rfl

/-- The sum of the diagonal coordinates within a specified block. -/
def lemma47ProductTrace (β : I → ℤ) (a : J) : ℤ :=
  ∑ i, if label i = a then β i else 0

private theorem trace_on_residual (β : I → ℤ) :
    lemma47ProductTrace e β none = ∑ i, (lemma47ProductWeight e β).holomorphic i := by
  unfold lemma47ProductTrace
  rw [← e.sum_comp (fun i ↦ if label i = none then β i else 0), Fintype.sum_sum_type]
  simp [lemma47ProductBlockLabel, lemma47ProductWeight]

private theorem trace_on_split (β : I → ℤ) (a : J₀) :
    lemma47ProductTrace e β (some a) = ∑ t : I₀ a, β (e (.inr ⟨a, t⟩)) := by
  classical
  have hn : (none : J) ≠ some a := (Option.some_ne_none a).symm
  unfold lemma47ProductTrace
  rw [← e.sum_comp (fun i ↦ if label i = some a then β i else 0), Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [lemma47ProductBlockLabel, Equiv.symm_apply_apply, hn, if_false,
    Finset.sum_const_zero, zero_add, Option.some.injEq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem productTrace_weightShift (β : I → ℤ) (a : J) (u v : I) (huv : label u = label v) :
    lemma47ProductTrace e (fun i ↦ β i + ((if i = u then 1 else 0) - (if i = v then 1 else 0))) a =
      lemma47ProductTrace e β a := by
  classical
  unfold lemma47ProductTrace
  have h (i : I) (w : I) : (if label i = a then (if i = w then (1 : ℤ) else 0) else 0) =
      if i = w then (if label w = a then 1 else 0) else 0 := by
    by_cases hi : i = w
    · subst w
      simp
    · simp [hi]
  have hsplit (i : I) :
      (if label i = a then β i + ((if i = u then (1 : ℤ) else 0) - (if i = v then 1 else 0)) else 0) =
        (if label i = a then β i else 0) +
          ((if label i = a then (if i = u then 1 else 0) else 0) -
           (if label i = a then (if i = v then 1 else 0) else 0)) := by
    by_cases he : label i = a <;> simp [he]
  simp only [hsplit, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, huv, sub_self, add_zero]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
  [LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
local notation "L" => matrixBlockLie label
local notation "H" => matrixDiagonalLie (n + 1)
local notation "W" β => weightSpace V ((matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ))) : H → ℂ)
private local instance : LieRingModule L V := LieRingModule.compLieHom V (matrixBlockLie label).incl
private local instance : LieModule ℂ L V := LieModule.compLieHom V (matrixBlockLie label).incl

/-- The highest weight of an irreducible product constituent dominates
each of its diagonal weights in the sense required for the first-level classification. -/
theorem lemma47ProductBlockDominates
    (U : LieSubmodule ℂ L V) (hU : IsAtom U)
    (μ : I → ℤ) (u : V) (hu : u ∈ U) (hu0 : u ≠ 0)
    (hμ : u ∈ W μ)
    (hupper : ∀ i j, label i = label j → pos i < pos j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (β : I → ℤ) (z : V) (hz : z ∈ U) (hz0 : z ≠ 0) (hzβ : z ∈ W β) :
    (lemma47ProductWeight e μ).BlockDominates (lemma47ProductWeight e β) := by
  let S : Set (I → ℤ) := {β | (∀ i, (lemma47ProductWeight e β).upper i ≤ (lemma47ProductWeight e μ).upper i) ∧
    (∀ a : J, lemma47ProductTrace e β a = lemma47ProductTrace e μ a)}
  have hshift (ξ : I → ℤ) (hξ : ξ ∈ S) (i j : I) (hl : label i = label j) (hp : pos j < pos i) :
      (fun l ↦ ξ l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))) ∈ S := by
    rcases hξ with ⟨hup, htr⟩
    refine ⟨fun l ↦ ?_, fun a ↦ (productTrace_weightShift e ξ a i j hl).trans (htr a)⟩
    let f : I := e (.inr ⟨.inl l, 0⟩)
    have hf : pos f = 0 := by simp [f, lemma47ProductBlockPosition, blockAxisOrdinal]
    have hfi : f ≠ i := by
      intro he
      rw [he] at hf
      omega
    have h := hup l
    change ξ f ≤ (lemma47ProductWeight e μ).upper l at h
    change ξ f + ((if f = i then 1 else 0) - (if f = j then 1 else 0)) ≤
      (lemma47ProductWeight e μ).upper l
    rw [if_neg hfi]
    split <;> omega
  obtain ⟨hup, htr⟩ := matrixBlock_weight_mem_of_closed label pos
    (lemma47ProductBlockPosition_injective_in_block e) U hU μ u hu hu0 hμ hupper S
    ⟨fun _ ↦ le_rfl, fun _ ↦ rfl⟩ hshift β z hz hz0 hzβ
  refine ⟨hup, fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, ?_⟩
  · have h := (htr (some (.inl i))).symm
    rw [trace_on_split, trace_on_split, Fin.sum_univ_two, Fin.sum_univ_two] at h
    exact h
  · have h := (htr (some (.inr (.inl i)))).symm
    rw [trace_on_split, trace_on_split, Fin.sum_univ_one, Fin.sum_univ_one] at h
    exact h
  · have h := (htr (some (.inr (.inr i)))).symm
    rw [trace_on_split, trace_on_split, Fin.sum_univ_one, Fin.sum_univ_one] at h
    exact h
  · exact ((trace_on_residual e μ).symm.trans (htr none).symm).trans (trace_on_residual e β)

end ClassicalFPP.SectionFour
