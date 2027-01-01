import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPairedSingle

/-! Invariance of split axes under paired compact actions. -/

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

private theorem polar_identity (v x : V) (w y : W) :
    (v + Complex.I • x) ⊗ₜ[ℂ] (w - Complex.I • y) +
    (v - Complex.I • x) ⊗ₜ[ℂ] (w + Complex.I • y) =
    (2:ℂ) • (v ⊗ₜ[ℂ] w + x ⊗ₜ[ℂ] y) := by
  simp only [TensorProduct.add_tmul,TensorProduct.sub_tmul,TensorProduct.tmul_add,
    TensorProduct.tmul_sub,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    smul_add,smul_sub,smul_smul,Complex.I_mul_I]
  module

theorem PolarAction.tensor {L : Module.End ℂ V} {R : Module.End ℂ W}
    {v x : V} {w y : W} {z : ℂ} (h : PolarAction L v x z) (h' : PolarAction R w y z)
    (hz : z ≠ 0) :
    L v ⊗ₜ[ℂ] R w + L x ⊗ₜ[ℂ] R y = v ⊗ₜ[ℂ] w + x ⊗ₜ[ℂ] y := by
  apply smul_right_injective (V ⊗[ℂ] W) (show (2:ℂ) ≠ 0 by norm_num)
  change (2:ℂ) • _ = (2:ℂ) • _
  rw [←polar_identity,←polar_identity]
  simp only [← map_smul,←map_add,←map_sub,h.positive,h.negative,h'.positive,h'.negative]
  rw [←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,mul_inv_cancel₀ hz,one_smul,
    ←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,inv_mul_cancel₀ hz,one_smul]

variable {T : Type} [Fintype T] [DecidableEq T]

omit [Fintype T] in
theorem PairedRows.matchedSigns (h : PairedRows γ ρ σ b c)
    (M : RealMotions γ ρ σ b) (N : RealMotions γ σ ρ c)
    (p : T ↪ I) (q : T ↪ J) (s : Finset T) (hs : Even s.card) :
    ∃ k : G, γ k = k⁻¹ ∧ (∀ i, ρ k (b (p i)) ⊗ₜ[ℂ] σ k (c (q i)) =
        b (p i) ⊗ₜ[ℂ] c (q i)) ∧ ∀ i, σ k (c (q i)) = halfSign s i • c (q i) := by
  obtain ⟨k,hk,h₁,h₂⟩ := h.halfTurns M N (s.map p) (s.map q) (by simp) (by simpa using hs)
  refine ⟨k,hk,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [h₁,h₂,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]
    unfold halfSign
    by_cases hi : i ∈ s <;> simp [hi]
  simpa [halfSign] using h₂ (q i)

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
theorem OnePlane.pull {L : Module.End ℂ V} {z : ℂ} (p : T ↪ I)
    {i j : T} (h : OnePlane L b (p i) (p j) z) :
    PolarAction L (b (p i)) (b (p j)) z ∧
    ∀ l, l ≠ i → l ≠ j → L (b (p l)) = b (p l) :=
  ⟨h.on_plane,fun _ hl hl' ↦ h.fixed _ (p.injective.ne hl) (p.injective.ne hl')⟩

#print axioms PolarAction.tensor
#print axioms PairedRows.matchedSigns
end ClassicalFPP.SectionSix
