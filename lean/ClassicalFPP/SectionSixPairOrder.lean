import ClassicalFPP.SectionSixPolarRotation

/-! Ordering the real axes of a changed column. -/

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

open VectorIndex

namespace AxisPairs
variable {f n : ℕ} (a : VectorIndex l δ ≃ Fin f)
  (hf : 2 * l + δ = f) (hδ : δ ≤ 1) (hn : 2 * n ≤ f + 1) (p : AxisPairs f n)

include hf hδ hn in
/-- Prescribe both members of every occupied pair. When one
real axis is left unpaired, it is the last member of the column. -/
theorem permutation :
    ∃ π : Equiv.Perm (Fin f),
    (∀ (i : Fin n) (j : Fin l), j.val = i.val →
      π (a (.inl j)) = p.left i ∧
        ∀ h : i.val < f - n, π (a (.inr (.inl j))) = p.right ⟨i.val, h⟩) ∧
    ∀ (i : Fin n) (h : 0 < δ), i.val = l → π (a (.inr (.inr ⟨0, h⟩))) = p.left i := by
  let first : Fin n → VectorIndex l δ := fun i ↦
    if h : i.val < l then .inl ⟨i.val, h⟩ else .inr (.inr ⟨0, by omega⟩)
  let second : Fin (min n l) → VectorIndex l δ := fun i ↦ .inr (.inl ⟨i.val, by omega⟩)
  let u := a ∘ Sum.elim first second
  let v : Fin n ⊕ Fin (min n l) → Fin f :=
    Sum.elim p.left (fun i ↦ p.right ⟨i.val, by omega⟩)
  have hu : Function.Injective u := by
    apply a.injective.comp
    rintro (i | i) (j | j) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, first, second] at h <;>
      (try split_ifs at h) <;> simp [Fin.ext_iff] at h ⊢ <;> omega
  have hv : Function.Injective v := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (p.left.injective h)
    · exact (p.disjoint _ _ h).elim
    · exact (p.disjoint _ _ h.symm).elim
    exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val (n := f - n)) (p.right.injective h)))
  obtain ⟨π, hπ⟩ := complete_axes hu hv
  refine ⟨π, ?_, ?_⟩
  · intro i j he
    have hl := hπ (.inl i)
    have hr := hπ (.inr ⟨i.val, by omega⟩)
    simp only [u, v, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, first, second,
      dif_pos (show i.val < l by omega)] at hl hr
    rw [show j = ⟨i.val, by omega⟩ from Fin.ext he]
    exact ⟨hl, fun _ ↦ hr⟩
  intro i h hi
  have hh := hπ (.inl i)
  simpa only [u, v, Function.comp_apply, Sum.elim_inl, first, dif_neg (show ¬i.val < l by omega)]
    using hh

end AxisPairs
end ClassicalFPP.SectionSix
