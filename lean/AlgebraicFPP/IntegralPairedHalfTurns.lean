import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPairedRows
import ClassicalFPP.SectionSixSignedRotations

/-! Half-turns in the prescribed coordinate planes. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups Representation
open ClassicalFPP.RationalComodule WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 710000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
open SectionSeven VectorIndex


variable {V W G I J : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]


variable {L : Module.End ℂ V} {x y : V} {z : ℂ}

theorem PolarAction.scalar (h : PolarAction L x y z) (he : z⁻¹ = z) :
    L x = z • x ∧ L y = z • y := by
  have a := h.positive
  have b := h.negative
  rw [he] at b
  rw [map_add,map_smul,smul_add] at a
  rw [map_sub,map_smul,smul_sub] at b
  constructor
  · apply smul_right_injective V (show (2 : ℂ) ≠ 0 by norm_num)
    linear_combination (norm := module) a + b
  · apply smul_right_injective V Complex.I_ne_zero
    apply smul_right_injective V (show (2 : ℂ) ≠ 0 by norm_num)
    linear_combination (norm := module) a - b

def halfSign (s : Finset I) (i : I) : ℂ := if i ∈ s then -1 else 1

variable {a ε n : ℕ} {p : VectorIndex a ε ≃ I} {b : Basis I ℂ V}

private def pairEmbedding (h : n ≤ a) (p : VectorIndex a ε ≃ I) :
    (Fin n ⊕ Fin n) ↪ I :=
  (Function.Embedding.sumMap (Fin.castLEEmb h)
    ((Fin.castLEEmb h).trans (Function.Embedding.inl : Fin a ↪ Fin a ⊕ Fin ε))).trans p.toEmbedding

omit [Fintype I] in
theorem RotatesPairs.half (h : RotatesPairs L (b.reindex p.symm) n (-1)) (hn : n ≤ a) :
    ∃ s : Finset I, s.card = 2*n ∧ ∀ i, L (b i) = halfSign s i • b i := by
  let u := pairEmbedding hn p
  let s := Finset.univ.map u
  refine ⟨s, by simp [s,two_mul], ?_⟩
  have ha (i : Fin a) : p (.inl i) ∈ s ↔ i.val < n := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,_,hj⟩
      cases j with
      | inl j =>
        have eq : Fin.castLE hn j = i := Sum.inl.inj (p.injective hj)
        exact eq ▸ j.isLt
      | inr j => cases p.injective hj
    intro hi
    exact ⟨.inl ⟨i.val,hi⟩,Finset.mem_univ _,rfl⟩
  have hb (i : Fin a) : p (.inr (.inl i)) ∈ s ↔ i.val < n := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,_,hj⟩
      cases j with
      | inr j =>
        have eq : Fin.castLE hn j = i := Sum.inl.inj (Sum.inr.inj (p.injective hj))
        exact eq ▸ j.isLt
      | inl j => cases p.injective hj
    intro hi
    exact ⟨.inr ⟨i.val,hi⟩,Finset.mem_univ _,rfl⟩
  have ht (i : Fin a) := (h.1 i).scalar (by split <;> norm_num)
  intro j
  obtain ⟨i,rfl⟩ := p.surjective j
  rcases i with i | i | i
  · simpa only [Basis.reindex_apply,Equiv.symm_symm,halfSign,ha] using (ht i).1
  · simpa only [Basis.reindex_apply,Equiv.symm_symm,halfSign,hb] using (ht i).2
  have hi : p (.inr (.inr i)) ∉ s := by
    rw [Finset.mem_map]
    rintro ⟨j,_,hj⟩
    rcases j with j|j <;> cases p.injective hj
  rw [halfSign,if_neg hi,one_smul]
  simpa using h.2 i

#print axioms RotatesPairs.half
end ClassicalFPP.SectionSix
