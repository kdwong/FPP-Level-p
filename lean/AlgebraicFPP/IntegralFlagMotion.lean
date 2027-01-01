import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalFixedRoots
import ClassicalFPP.SectionSixMovingRay

/-! Ordering the real lines and the real planes in one restricted root system. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 460000
namespace ClassicalFPP.SectionSix.IntegralDatum
open SectionSeven SectionSeven.SignedOrder

variable (R : IntegralDatum)

/-- Coordinates on the split centre of the inducing group, one per block. -/
abbrev Blocks := Fin R.f ⊕ Fin R.r

abbrev blockNumber := R.f + R.r

abbrev slot : R.Blocks ≃ Fin R.blockNumber := finSumFinEquiv

def exponents (i : Fin R.blockNumber) : ℝ :=
  Sum.elim R.x R.y (R.slot.symm i)

def movingBlocks (I : Finset (Fin R.f)) : Finset (Fin R.blockNumber) :=
  I.map (Function.Embedding.inl.trans R.slot.toEmbedding)

@[simp] theorem exponents_line (i : Fin R.f) : R.exponents (R.slot (.inl i)) = R.x i := by
  rw [exponents, Equiv.symm_apply_apply]; rfl

@[simp] theorem exponents_plane (a : Fin R.r) : R.exponents (R.slot (.inr a)) = R.y a := by
  rw [exponents, Equiv.symm_apply_apply]; rfl

variable {R} {I : Finset (Fin R.f)}

@[simp] theorem moving_line (i : Fin R.f) : R.slot (.inl i) ∈ R.movingBlocks I ↔ i ∈ I := by
  simp [movingBlocks]

@[simp] theorem static_plane (a : Fin R.r) : R.slot (.inr a) ∉ R.movingBlocks I := by
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_map.mp h
  exact Sum.inl_ne_inr (R.slot.injective (show R.slot (.inl i) = R.slot (.inr a) from he))

theorem moving_iff {p} : p ∈ R.movingBlocks I ↔ ∃ i ∈ I, R.slot (.inl i) = p := by
  rw [movingBlocks,Finset.mem_map]; rfl

/-- The determinant has coefficient two in the inducing functional, but
it is the exponent itself which is compared to a real line. -/
theorem Admissible.block_motion (h : R.Admissible I) :
    LineMotion R.d R.exponents (R.movingBlocks I) := by
  refine ⟨h.nonempty.map, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨i|a,rfl⟩ := R.slot.surjective p
    · rw [exponents_line]; exact R.line_nonneg i
    · rw [exponents_plane]; exact R.plane_nonneg a
  · intro hd hc
    have hr := R.no_planes_of_split hd
    obtain ⟨i, hi, hx⟩ := h.fixed_zero hd (by unfold blockNumber at hc; unfold c; omega)
    exact ⟨_,mt (moving_line i).mp hi, (R.exponents_line i).trans hx⟩
  · intro p hp hd
    obtain ⟨i, hi, rfl⟩ := moving_iff.mp hp
    rw [exponents_line]
    exact lt_of_le_of_lt (by positivity) (h.sphere i hi hd)
  · intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := moving_iff.mp hp
    rw [exponents_line]
    obtain ⟨j|a,rfl⟩ := R.slot.surjective q
    · rw [exponents_line]
      exact h.line i hi j (mt (moving_line j).mpr hq)
    · rw [exponents_plane]
      have hl : 2 ≤ (R.l a : ℝ) := by exact_mod_cast (R.degrees a).1
      linarith [h.plane i hi a]
  · intro p hp q hq ne
    obtain ⟨i,hi,rfl⟩ := moving_iff.mp hp
    obtain ⟨j,hj,rfl⟩ := moving_iff.mp hq
    rw [exponents_line, exponents_line]
    exact h.sum i hi j hj (fun h ↦ ne (congrArg (fun k ↦ R.slot (.inl k)) h))

#print axioms Admissible.block_motion
end ClassicalFPP.SectionSix.IntegralDatum
