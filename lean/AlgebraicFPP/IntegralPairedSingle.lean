import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPairedSigns
import ClassicalFPP.SectionSixLargeRotations

/-! Transport of simultaneous rotations by independent real orthogonal changes of basis. -/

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


variable {γ : G ≃* G} {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis J ℂ W}

open private perm_pair from ClassicalFPP.SectionSixLargeRotations

structure OnePlane (L : Module.End ℂ V) (b : Basis I ℂ V) (i j : I) (z : ℂ) : Prop where
  on_plane : PolarAction L (b i) (b j) z
  fixed : ∀ l, l ≠ i → l ≠ j → L (b l) = b l

private theorem plane_transport {k : G} (M : RealMotions γ ρ σ b)
    {i j i₀ j₀ : I} {z : ℂ} (hij : i ≠ j) (hij₀ : i₀ ≠ j₀)
    (hf : ∃ a, i ≠ a ∧ j ≠ a) (h : OnePlane (ρ k) b i₀ j₀ z) :
    ∃ r, γ r = r ∧ σ r = 1 ∧ OnePlane (ρ (r*k*r⁻¹)) b i j z := by
  obtain ⟨a,ha,ha'⟩ := hf
  obtain ⟨π,hi,hj⟩ := perm_pair hij hij₀
  obtain ⟨r,neg,⟨hr,hσ⟩,hr'⟩ := M.signed π (fun _ ↦ false) a
  have h₁ : ρ r (b i₀) = b i := by simpa [hi,ha,reflectVector] using hr' i
  have h₂ : ρ r (b j₀) = b j := by simpa [hj,ha',reflectVector] using hr' j
  have hc (v) : ρ (r*k*r⁻¹) (ρ r v) = ρ r (ρ k v) := by
    rw [← Module.End.mul_apply,←map_mul,inv_mul_cancel_right,map_mul,Module.End.mul_apply]
  refine ⟨r,hr,hσ,⟨⟨?_,?_⟩,?_⟩⟩
  · have he := hc (b i₀ + Complex.I • b j₀)
    rw [h.on_plane.positive,map_smul,map_add,map_smul,h₁,h₂] at he
    exact he
  · have he := hc (b i₀ - Complex.I • b j₀)
    rw [h.on_plane.negative,map_smul,map_sub,map_smul,h₁,h₂] at he
    exact he
  intro l hl hl'
  have he := hc (b (π l))
  rw [h.fixed _ (by rw [←hi]; exact π.injective.ne hl)
    (by rw [←hj]; exact π.injective.ne hl'),hr'] at he
  cases ht : (if l = a then neg else false) <;> simpa [reflectVector,ht] using he

private theorem single_of_rotation {a ε : ℕ} {k : G} {z : ℂ} (M : RealMotions γ ρ σ b)
    (p : VectorIndex a ε ≃ I) (hε : ε ≤ 1)
    {i j : I} (hij : i ≠ j) (hf : ∃ a, i ≠ a ∧ j ≠ a)
    (h : RotatesPairs (ρ k) (b.reindex p.symm) 1 z) :
    ∃ r, γ r = r ∧ σ r = 1 ∧ OnePlane (ρ (r*k*r⁻¹)) b i j z := by
  have ht := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial I from ⟨i,j,hij⟩)
  rw [← Fintype.card_congr p] at ht
  simp only [VectorIndex,Fintype.card_sum,Fintype.card_fin] at ht
  let w : Fin a := ⟨0,by omega⟩
  refine plane_transport (k := k) M hij (p.injective.ne
    (show (Sum.inl w : VectorIndex a ε) ≠ .inr (.inl w) by simp)) hf ⟨?_,?_⟩
  · simpa [w] using h.1 w
  have ht' (l : Fin a) (hl : l ≠ w) :
      ρ k (b (p (.inl l))) = b (p (.inl l)) ∧
      ρ k (b (p (.inr (.inl l)))) = b (p (.inr (.inl l))) := by
    have hn : ¬ l.val < 1 := by intro e; apply hl; apply Fin.ext; exact Nat.eq_zero_of_le_zero (by omega)
    have hv := h.1 l
    rw [if_neg hn] at hv
    simpa using hv.scalar inv_one
  intro l hl hl'
  obtain ⟨t,rfl⟩ := p.surjective l
  rcases t with l | l | l
  · exact (ht' l (by rintro rfl; exact hl rfl)).1
  · exact (ht' l (by rintro rfl; exact hl' rfl)).2
  simpa using h.2 l

theorem PairedRows.single (h : PairedRows γ ρ σ b c)
    (M : RealMotions γ ρ σ b) (N : RealMotions γ σ ρ c)
    {i j : I} {i' j' : J} (hij : i ≠ j) (hij' : i' ≠ j')
    (hf : ∃ a, i ≠ a ∧ j ≠ a) (hf' : ∃ a, i' ≠ a ∧ j' ≠ a)
    (z : ℂˣ) (hz : conj (z : ℂ) = (z : ℂ)) :
    ∃ k : G, γ k = k⁻¹ ∧ OnePlane (ρ k) b i j z ∧ OnePlane (σ k) c i' j' z := by
  obtain ⟨a,ε,d,δ,p,q,hε,hδ,H⟩ := h
  have hi := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial I from ⟨i,j,hij⟩)
  have hj := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial J from ⟨i',j',hij'⟩)
  obtain ⟨k,hk,hb,hc⟩ := H 1 (by omega) (by omega) z hz
  exact transport_pair (ρ := ρ) (σ := σ) k hk
    (fun L ↦ OnePlane L b i j z) (fun L ↦ OnePlane L c i' j' z)
    (single_of_rotation M p hε hij hf hb) (single_of_rotation N q hδ hij' hf' hc)

#print axioms PairedRows.single
end ClassicalFPP.SectionSix
