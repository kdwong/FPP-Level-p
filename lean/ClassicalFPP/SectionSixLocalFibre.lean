import ClassicalFPP.SectionSixEndCircle
import ClassicalFPP.SectionSixLocalWall

/-! Compact branching at the moving walls. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open Representation
namespace IntegralDatum
variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}

namespace Wall

/-- An actual two-line circle eigenspace, including its central
element of order two. Reversing all inducing signs gives the same
central eigenvalue. -/
def LineFibre (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) (τ : Representation ℂ K U)
    (t : ℕ) (i j : Fin R.f) : Prop :=
  ∃ (F : CircleFrame α ρ) (s : evenAxisSigns (Fin R.f) → K)
    (u : U) (f : Dual ℂ U) (S : Finset (Fin R.f)), F.OccursWith τ Finset.univ t ∧
    (S = R.odd ∨ S = R.oddᶜ) ∧ f u ≠ 0 ∧
    τ (s (axisPairFlip i j)) u = (-1 : ℂ) ^ t • u ∧
    ∀ v, f (τ (s (axisPairFlip i j)) v) = axisCharacterScalar S (axisPairFlip i j) * f v

/-- A local constituent on three axes. Its highest circle weight is
t. On restriction to the old plane it has a discrete-series weight,
of the form l+2m in one of the orientations. -/
def PlaneFibre (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) (τ : Representation ℂ K U)
    (t : ℕ) (a : Fin R.r) : Prop :=
  ∃ (F : CircleFrame α ρ) (V : Submodule ℂ U),
    F.OccursWith τ (Finset.univ.erase a) t ∧
    (∀ (s : ℕ) (v : U), v ∈ V → v ≠ 0 → τ (F.circle none) v = F.unit ^ (s : ℤ) • v → s ≤ t) ∧
    ∃ (m : ℕ) (v : U), v ∈ V ∧ v ≠ 0 ∧
      τ (F.circle none) v = F.unit ^ ((R.l a + 2 * m : ℕ) : ℤ) • v

/-- The compact subspaces used in restricting a detecting type to
one rank-one exchange. -/
def LocalFibre {I : Finset (Fin R.f)} (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) (τ : Representation ℂ K U)
    (t : ℕ) : R.Wall I → Prop
  | .sum i j _ _ _ | .line i j _ _ _ => LineFibre α ρ τ t i j
  | .plane _ a _ _ => PlaneFibre α ρ τ t a
  | .sphere .. => ∃ (F : EndCircle α ρ) (u : U), u ≠ 0 ∧ τ F.circle u = F.unit ^ (t : ℤ) • u

private theorem neg_pow_parity (t : ℕ) :
    (-1 : ℂ) ^ t = (-1 : ℂ) ^ (t % 2) := by
  conv_lhs => rw [← Nat.mod_add_div t 2, pow_add, pow_mul]
  norm_num

private theorem pair_flip (i j : Fin R.f) :
    axisCharacterScalar R.odd (axisPairFlip i j) = (-1 : ℂ) ^
      (parity (R := R) R.odd i + parity (R := R) R.odd j) := by
  rw [axisCharacterScalar, axisCharacter_pairFlip, parity, parity]
  split_ifs <;> norm_num

private theorem parity_of_line {i j : Fin R.f} {t : ℕ} (h : LineFibre α ρ τ t i j) :
    t % 2 = pairParity R i j := by
  obtain ⟨_, s, u, f, S, _, hor, hu, h₁, h₂⟩ := h
  have e : (-1 : ℂ) ^ t = axisCharacterScalar R.odd (axisPairFlip i j) := by
    apply mul_right_cancel₀ hu
    have hf := h₂ u
    rw [h₁, map_smul, smul_eq_mul] at hf
    rcases hor with he | he
    · rwa [he] at hf
    · rwa [he, axisCharacterScalar_compl] at hf
  rw [pair_flip, neg_pow_parity t, neg_pow_parity (parity (R := R) R.odd i +
    parity (R := R) R.odd j)] at e
  change (-1 : ℂ) ^ (t % 2) = (-1 : ℂ) ^ (pairParity R i j) at e
  have hle : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have hle' : pairParity R i j < 2 := Nat.mod_lt _ (by decide)
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with h₀ | h₀
  · by_cases h₁ : pairParity R i j = 0
    · exact h₀.trans h₁.symm
    rw [h₀, show pairParity R i j = 1 by omega] at e
    norm_num at e
  · by_cases h₁ : pairParity R i j = 1
    · exact h₀.trans h₁.symm
    rw [h₀, show pairParity R i j = 0 by omega] at e
    norm_num at e

theorem local_contributes {I : Finset (Fin R.f)} {w : R.Wall I} {n t : ℕ}
    [IsIrreducible τ] (S : Subrepresentation (α.tprod (R.columnRepresentation ρ n)))
    (ho : Occurs (V := ↥S.toSubmodule) τ S.toRepresentation)
    (h : w.LocalFibre α ρ τ t) : w.Contributes t := by
  obtain ⟨j, hj⟩ := tensor_embedding S ho
  cases w with
  | sum i k _ _ _ | line i k _ _ _ =>
    have he := parity_of_line (α := α) (ρ := ρ) (τ := τ) (i := i) (j := k) (t := t) h
    obtain ⟨F, _, _, _, _, ht, _⟩ := h
    exact ⟨F.monomial j hj ht, he⟩
  | plane _ a _ _ =>
    obtain ⟨F, V, ht, hmax, m, v, hv, hn, he⟩ := h
    exact ⟨F.monomial j hj ht, (Nat.le_add_right _ _).trans (hmax _ v hv hn he)⟩
  | sphere _ _ _ =>
    obtain ⟨F, u, hu, he⟩ := h
    exact F.degree j hj ⟨u, hu, he⟩

end Wall
end IntegralDatum
end ClassicalFPP.SectionSix
