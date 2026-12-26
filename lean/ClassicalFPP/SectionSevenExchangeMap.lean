import ClassicalFPP.SectionSevenCoupling
import ClassicalFPP.SectionSevenExchange
import ClassicalFPP.SectionSevenComparison
import ClassicalFPP.SectionSevenBranching

/-! The adjacent exchange type. The calculation takes place in one
orientation at a time. Interchanging the two simple compact ideals
reverses the second weight. -/

noncomputable section
open Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ClassicalFPP.SectionSeven.LocalOperator

/-- The compact multiplication and the intertwining equation on a
Grassmannian. Multiplication is equivariant for the lowering operator,
and the projection retains the image of the indicated highest space.
The trace-free action changes a discrete-series fibre degree by two. -/
structure Exchange (D : LocalOperator) (L k : ℕ) where
  P : Type
  [addP : AddCommGroup P]
  [spaceP : Module ℂ P]
  U : Type
  [addU : AddCommGroup U]
  [spaceU : Module ℂ U]
  G : Coupling P U ((L : ℂ) + k) ((L : ℂ) - k)
  frame : P → Frame D.K D.V
  inclusion : U →ₗ[ℂ] D.V
  π : D.V →ₗ[ℂ] D.F
  M : P ⊗[ℂ] U →ₗ[ℂ] D.V
  multiply : ∀ Y u, M (Y ⊗ₜ[ℂ] u) = (frame Y).M (inclusion u)
  lower : End ℂ D.V
  equivariant : ∀ w, M (diagonal G.C.f G.D.f w) = lower (M w)
  projection : ∀ w, G.highest w → D.i (π (M w)) = M w
  H : P ⊗[ℂ] U →ₗ⋆[ℂ] P ⊗[ℂ] U →ₗ[ℂ] ℂ
  positive : ∀ x, x ≠ 0 → 0 < (H x x).re
  selfadjoint : ∀ x y, H x (G.A.h.rTensor U y) = H (G.A.h.rTensor U x) y
  adjoint : ∀ x y, H x (diagonal G.C.f G.D.f y) = H (diagonal G.C.e G.D.e x) y
  ev : Dual ℂ D.V
  evaluation : ∀ w, ev (M w) = H (G.p ⊗ₜ[ℂ] G.u) w
  σ : ℂ
  orientation : σ ^ 2 = 1
  source : ∀ Y, (frame Y).casimir.comp inclusion = exchangeCasimir L (σ * k) • inclusion
  target : ∀ Y, π.comp (frame Y).casimir = exchangeCasimir (L + 1) (σ * (k - 1)) • π
  traceFree : P → End ℂ D.V
  raises : ∀ Y u, π (traceFree Y (inclusion u)) ≠ 0 →
    ∃ p q B : ℤ, |B| = (k : ℤ) - 1 ∧ ExchangeWeight (L + 1) B p q ∧
      (L : ℤ) + k + 2 ≤ |p| + |q|
  intertwines : ∀ Y u, D.Compares (fun z ↦
    π (((frame Y).differential z 0 + traceFree Y) (inclusion u)))

attribute [instance] Exchange.addP Exchange.spaceP Exchange.addU Exchange.spaceU

namespace Exchange

variable {D : LocalOperator} {L k : ℕ} (E : D.Exchange L k)

theorem coupling (hk : 2 ≤ k) :
    ∃ (Y : E.P) (u : E.U), E.π ((E.frame Y).M (E.inclusion u)) ≠ 0 := by
  have hn : (L : ℂ) + k ≠ 0 := by exact_mod_cast (show L + k ≠ 0 by omega)
  have hv := E.G.pairing hn E.H E.positive E.selfadjoint E.adjoint
  by_contra! hz
  have h : E.π.comp E.M = 0 := by
    apply TensorProduct.ext'
    intro Y u
    simp only [LinearMap.comp_apply, E.multiply, hz, LinearMap.zero_apply]
  have he := LinearMap.congr_fun h E.G.w
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at he
  apply hv
  rw [← E.evaluation, E.equivariant, ← E.projection _ E.G.highest_w, he]
  simp

theorem traceFree_vanishes (Y : E.P) :
    E.π.comp ((E.traceFree Y).comp E.inclusion) = 0 := by
  apply LinearMap.ext
  intro u
  change E.π (E.traceFree Y (E.inclusion u)) = 0
  by_contra h
  obtain ⟨p, q, B, hb, hw, hsum⟩ := E.raises Y u h
  have := (exchange_weights hw).2.2.1
  omega

include E in
theorem transition (hk : 2 ≤ k) : D.Transition (((L : ℝ) - k + 2) / 2) := by
  obtain ⟨Y, u, hu⟩ := E.coupling hk
  apply (E.intertwines Y u).transition _ hu
  intro z
  have hh := LinearMap.congr_fun (exchange_transition (E.frame Y) E.inclusion E.π L k E.σ
    z 0 E.orientation (E.source Y) (E.target Y) (E.traceFree Y) (E.traceFree_vanishes Y)) u
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, sub_zero, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    using hh

end Exchange
end ClassicalFPP.SectionSeven.LocalOperator
