import ClassicalFPP.SectionSixSignedRotations
import ClassicalFPP.SectionSixRowBasis

/-! Polarization of real axes and the last coordinate of a compact row. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι V K : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  {s r l δ : ℕ} {ρ : Representation ℂ K V}

namespace VectorIndex

def polar (b : VectorIndex l δ → V) (i : Fin l) (t : Bool) :=
  b (.inl i) + Complex.I • reflectVector t (b (.inr (.inl i)))

def endpoint (δ : ℕ) (i : Fin l) (neg : Bool) : Bool :=
  if δ = 0 ∧ i.val + 1 = l then neg else false

def orientUnit (neg : Bool) : ℂˣ := if neg then -1 else 1

/-- The axis on which to correct the determinant. -/
def lastAxis (h : 0 < 2 * l + δ) : VectorIndex l δ :=
  if hδ : 0 < δ then .inr (.inr ⟨0, hδ⟩) else .inr (.inl ⟨l - 1, by omega⟩)

theorem lastAxis_ne (h : 0 < 2 * l + δ) (i : Fin l) :
    Sum.inl i ≠ lastAxis h := by
  simp [lastAxis]; split <;> simp

theorem lastAxis_iff (h : 0 < 2 * l + δ) (i : Fin l) :
    Sum.inr (Sum.inl i) = lastAxis h ↔ δ = 0 ∧ i.val + 1 = l := by
  unfold lastAxis
  split <;> simp [Fin.ext_iff] <;> omega

end VectorIndex

open VectorIndex

variable [Fintype ι] [DecidableEq ι] {b : ι → V} {P : K → Prop}

/-- The prescribed pairs can be taken to the initial isotropic
vectors. Only the last pair in even dimension may have to be reversed.
In odd dimension the unpaired real axis absorbs the correction. -/
theorem HasRotations.polarize (G : HasRotations ρ b P)
    (a : VectorIndex l δ ≃ ι) (h : 0 < 2 * l + δ)
    (π : Equiv.Perm ι) (t : Fin l → Bool) :
    ∃ (k : K) (neg : Bool), P k ∧
      (∀ i, ρ k (polar (b ∘ π ∘ a) i (t i)) = polar (b ∘ a) i (endpoint δ i neg)) ∧
      ∀ hδ : 0 < δ, let j : VectorIndex l δ := .inr (.inr ⟨0, hδ⟩)
        ρ k (b (π (a j))) = (orientUnit neg : ℂ) • b (a j) := by
  let u : VectorIndex l δ → Bool := Sum.elim (fun _ ↦ false) (Sum.elim t fun _ ↦ false)
  obtain ⟨k, neg, hp, hk⟩ := G.signed π (u ∘ a.symm) (a (lastAxis h))
  refine ⟨k, neg, hp, ?_, ?_⟩
  · intro i
    have hx := hk (a (.inl i))
    have hy := hk (a (.inr (.inl i)))
    simp only [a.injective.eq_iff, lastAxis_ne, if_false, Function.comp_apply,
      Equiv.symm_apply_apply, u, Sum.elim_inl, reflectVector, Bool.false_eq_true] at hx
    simp only [a.injective.eq_iff, lastAxis_iff, Function.comp_apply, Equiv.symm_apply_apply,
      u, Sum.elim_inr, Sum.elim_inl] at hy
    simp only [polar, Function.comp_apply, map_add, hx, map_smul]
    cases ht : t i <;> cases hn : endpoint δ i neg <;>
      simp only [endpoint] at hn <;>
      simp [ht, hn, reflectVector] at hy ⊢ <;> simp [hy]
  · intro hδ j
    have he : j = lastAxis h := by simp [lastAxis, hδ, j]
    have hm := hk (a j)
    rw [if_pos (congrArg a he)] at hm
    simp only [Function.comp_apply, Equiv.symm_apply_apply, j, u, Sum.elim_inr] at hm
    rw [hm]
    cases neg <;> simp [orientUnit, reflectVector, j]

end ClassicalFPP.SectionSix
