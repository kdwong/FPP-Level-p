import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowSpaces
import AlgebraicFPP.PlaneRowIsomorphism

/-! Joint highest weight and its two factors. -/

noncomputable section
open Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {M : Type} [AddCommGroup M] [Module ℂ M]


namespace TwoRows



variable {A B : Subalgebra ℂ (End ℂ M)} {u : M} {r b : ℕ}
  {T : Fin r → End ℂ M} {S : Fin b → End ℂ M}
  {l : Fin r → ℕ} {β : Fin b → ℂ}

def topValue (l : Fin r → ℕ) (i : Fin r) : ℂ := highestRow l ∅ i

structure HighestRows (A B : Subalgebra ℂ (End ℂ M)) (u : M)
    (T : Fin r → End ℂ M) (S : Fin b → End ℂ M)
    (l : Fin r → ℕ) (β : Fin b → ℂ) : Prop where
  rows : TwoRows A B
  first : ∀ i, T i ∈ A
  second : ∀ j, S j ∈ B
  nonzero : u ≠ 0
  high : weight T (topValue l) u
  spin : weight S β u
  line : ∀ v, weight T (topValue l) v → weight S β v → v ∈ ℂ ∙ u
  basis : ∃ (ι : Type) (_ : Fintype ι) (e : Basis ι ℂ M),
    ∀ j, (∃ w : Fin r → ℤ, weight T (fun i ↦ (w i:ℂ)) (e j)) ∧
      ∃ z, weight S z (e j)
  diagram : Diagram (highestRow l ∅) (occurs T)

namespace HighestRows
variable (h : HighestRows A B u T S l β)

include h
theorem left_top : Nonempty (TopProjection A u) := by
  obtain ⟨ι,_,e,he⟩ := h.basis
  choose w hw using fun j ↦ (he j).1
  exact exists_projection T (topValue l) e (fun j i ↦ (w j i:ℂ)) h.first hw
    h.rows S β h.second h.high h.spin h.line

theorem right_top : Nonempty (TopProjection B u) := by
  obtain ⟨ι,_,e,he⟩ := h.basis
  choose z hz using fun j ↦ (he j).2
  exact exists_projection S β e z h.second hz h.rows.flip T (topValue l) h.first h.spin h.high
    fun v hv ht ↦ h.line v ht hv

theorem row :
    ∃ U : EvenRow l (⟨u,self_mem A u⟩ : cyclic A u),
      U.HasTorus (fun i ↦ act u (⟨T i,h.first i⟩ : A)) := by
  obtain ⟨ι,_,e,he⟩ := h.basis
  exact h.rows.even_row h.right_top.some h.nonzero T h.first e (fun j ↦ (he j).1)
    l h.diagram h.high (fun v hv hw ↦ h.line v hw fun j ↦
      h.rows.flip.fixed_by_other (h.second j) (h.spin j) hv)

theorem product : Function.Bijective (TensorProduct.lift (multiply A B u)) :=
  h.rows.bijective h.left_top.some h.nonzero

end HighestRows
end TwoRows
end ClassicalFPP.SectionSeven
