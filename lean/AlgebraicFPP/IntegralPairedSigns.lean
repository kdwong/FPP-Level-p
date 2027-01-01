import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPairedHalfTurns
import ClassicalFPP.SectionSixSignedRotations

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

def RealMotions (γ : G ≃* G) (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (b : Basis I ℂ V) : Prop :=
  HasRotations ρ b (fun k ↦ γ k = k ∧ σ k = 1)

theorem transport_pair (k : G) (hk : γ k = k⁻¹)
    (H : Module.End ℂ V → Prop) (L : Module.End ℂ W → Prop)
    (h : ∃ r, γ r = r ∧ σ r = 1 ∧ H (ρ (r*k*r⁻¹)))
    (l : ∃ s, γ s = s ∧ ρ s = 1 ∧ L (σ (s*k*s⁻¹))) :
    ∃ p : G, γ p = p⁻¹ ∧ H (ρ p) ∧ L (σ p) := by
  obtain ⟨r,hr,hr',h'⟩ := h
  obtain ⟨s,hs,hs',l'⟩ := l
  refine ⟨r*(s*k*s⁻¹)*r⁻¹,by simp [hr,hs,hk,mul_assoc],?_,?_⟩
  · have he : ρ s⁻¹ = 1 := by simpa [hs'] using (map_mul ρ s s⁻¹).symm
    simpa only [map_mul,hs',he,one_mul,mul_one] using h'
  have he : σ r⁻¹ = 1 := by simpa [hr'] using (map_mul σ r r⁻¹).symm
  simpa only [map_mul,hr',he,one_mul,mul_one] using l'

private theorem sign_transport {k : G} (M : RealMotions γ ρ σ b) (s t : Finset I)
    (he : s.card = t.card) (h : ∀ i, ρ k (b i) = halfSign s i • b i) :
    ∃ r, γ r = r ∧ σ r = 1 ∧ ∀ i, ρ (r*k*r⁻¹) (b i) = halfSign t i • b i := by
  cases isEmpty_or_nonempty I with
  | inl h₀ => exact ⟨1,map_one γ,map_one σ,fun i ↦ isEmptyElim i⟩
  | inr h₀ =>
    let e : t ≃ s := Fintype.equivOfCardEq (by simpa using he.symm)
    obtain ⟨π,hπ⟩ := complete_axes (u := fun i : t ↦ i.val) (v := fun i ↦ (e i).val)
      Subtype.val_injective (Subtype.val_injective.comp e.injective)
    have hf (i : I) : halfSign s (π i) = halfSign t i := by
      have hi : π i ∈ s ↔ i ∈ t := by
        constructor
        · intro hi
          obtain ⟨j,hj⟩ := e.surjective ⟨π i,hi⟩
          rw [←π.injective ((hπ j).trans (congrArg Subtype.val hj))]
          exact j.property
        intro hi
        exact (hπ ⟨i,hi⟩).symm ▸ (e ⟨i,hi⟩).property
      simp [halfSign,hi]
    obtain ⟨r,neg,⟨hr,hσ⟩,hr'⟩ := M.signed π (fun _ ↦ false) h₀.some
    refine ⟨r,hr,hσ,fun i ↦ ?_⟩
    have heq : ρ (r*k*r⁻¹) (ρ r (b (π i))) = halfSign t i • ρ r (b (π i)) := by
      rw [← Module.End.mul_apply,←map_mul,inv_mul_cancel_right,map_mul,
        Module.End.mul_apply,h,hf,map_smul]
    rw [hr'] at heq
    cases ht : (if i = h₀.some then neg else false) <;>
      simpa only [ht,reflectVector,Bool.false_eq_true,if_false,if_true,map_neg,smul_neg,
        neg_inj] using heq

theorem PairedRows.halfTurns (h : PairedRows γ ρ σ b c)
    (M : RealMotions γ ρ σ b) (N : RealMotions γ σ ρ c)
    (s : Finset I) (t : Finset J) (he : s.card = t.card) (ht : Even t.card) :
    ∃ k : G, γ k = k⁻¹ ∧
      (∀ i, ρ k (b i) = halfSign s i • b i) ∧
      ∀ j, σ k (c j) = halfSign t j • c j := by
  obtain ⟨a,ε,d,δ,p,q,hε,hδ,H⟩ := h
  obtain ⟨n,hn⟩ := ht
  rw [←two_mul] at hn
  have h₁ : 2*n ≤ Fintype.card I := hn ▸ he ▸ Finset.card_le_univ s
  have h₂ : 2*n ≤ Fintype.card J := hn ▸ Finset.card_le_univ t
  obtain ⟨k,hk,hb,hc⟩ := H n h₁ h₂ (-1) (by simp)
  rw [←Fintype.card_congr p] at h₁
  rw [←Fintype.card_congr q] at h₂
  simp only [VectorIndex,Fintype.card_sum,Fintype.card_fin] at h₁ h₂
  obtain ⟨u,hu,hu'⟩ := RotatesPairs.half (p := p) (b := b) hb (by omega)
  obtain ⟨v,hv,hv'⟩ := RotatesPairs.half (p := q) (b := c) hc (by omega)
  exact transport_pair (ρ := ρ) (σ := σ) k hk
    (fun L ↦ ∀ i, L (b i) = halfSign s i • b i)
    (fun L ↦ ∀ j, L (c j) = halfSign t j • c j)
    (sign_transport M u s (by omega) hu') (sign_transport N v t (by omega) hv')

#print axioms PairedRows.halfTurns
end ClassicalFPP.SectionSix
