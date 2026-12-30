import SharedGK.Modules.Basic
import AlgebraicFPP.SpinEndSpectrum

/-! The allowed raising steps on the exchange and short-root circles. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes
open Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
  ClassicalFPP.CompactFactor ClassicalFPP.RationalComodule
variable {n c : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (τ : CompactType A) (E : LocalOperator)

open ClassicalFPP.SectionThree

/-- A normalized vector and its raising operator on the source and
target of the rank-one intertwining integral. The target action is
written after the reflection. -/
structure CircleRaising (E : LocalOperator) (j : ℤ) where
  u : E.V
  w : E.W
  v : E.F
  nonzero : v ≠ 0
  B : ℂ → End ℂ E.V
  C : ℂ → End ℂ E.W
  normalized : ∀ s : ℝ, 0 < s → E.A s u = w
  intertwines : ∀ s : ℝ, 0 < s → (E.A s).comp (B s) = (C (-s)).comp (E.A s)
  raise : ∀ z : ℂ, B z u = E.i (circleRaisingOperator z (circleWeight j) 0 • v)
  reflect : ∀ z : ℂ, C z w = -E.j (circleRaisingOperator z (circleWeight j) 0 • v)

theorem CircleRaising.circle {E : LocalOperator} {j : ℤ} (R : CircleRaising E j) :
    E.Circle j := by
  refine ⟨R.v,R.nonzero,fun s hs ↦ ?_⟩
  have h := LinearMap.congr_fun (R.intertwines s hs) R.u
  simp only [LinearMap.comp_apply,R.raise,R.normalized s hs,Complex.ofReal_neg,R.reflect] at h
  exact h

/-- The weight of the target on an exchange circle, with either
orientation allowed by the ordered choice of planes. -/
def ExchangeCircle : Prop :=
  E.Normalized ∨ ∃ (p : Pl n) (q : Pl c) (j : ℤ) (v : Fin τ.dim → ℂ),
    v ≠ 0 ∧ -1 ≤ j ∧
    angularGenerator D τ.action p q v = ((j+2 : ℤ) : ℂ) • v ∧
    (j ≤ 0 → Nonempty (CircleRaising E j))

def ShortCircle : Prop :=
  E.Normalized ∨ ∃ (p : Pl n) (j : ℤ) (v : Fin τ.dim → ℂ),
    v ≠ 0 ∧ -1 ≤ j ∧
    endGenerator D τ.action p v = (((j+2 : ℤ) : ℂ)/2) • v ∧
    (j ≤ 0 → Nonempty (CircleRaising E j))

theorem exchangeCircle_comparison (h : HasLineWeights D τ) (r : ExchangeCircle D τ E) :
    E.LineCircle := by
  rcases r with h₀ | ⟨p,q,j,v,hv,hj,he,hc⟩
  · refine ⟨0,⟨1,-1,0,by norm_num,by norm_num,by norm_num,by norm_num⟩,
      fun _ ↦ h₀,?_,?_⟩ <;> norm_num
  have hw := (h p q _ v hv he).of_int
  have hb := hw.bound
  rw [abs_of_nonneg (by omega : 0 ≤ j+2)] at hb
  obtain ⟨R⟩ := hc (by omega)
  refine ⟨j+2,hw,fun h₀ ↦ False.elim (by omega),?_,?_⟩
  · intro hu
    rw [abs_of_nonneg (by omega : 0 ≤ j+2)] at hu
    right
    have : j = -1 := by omega
    exact this ▸ R.circle
  intro hu
  rw [abs_of_nonneg (by omega : 0 ≤ j+2)] at hu
  have : j = 0 := by omega
  exact this ▸ R.circle

theorem shortCircle_comparison (h : HasEndWeights D τ) (r : ShortCircle D τ E) :
    E.Normalized ∨ E.Circle (-1) := by
  rcases r with h₀ | ⟨p,j,v,hv,hj,he,hc⟩
  · exact Or.inl h₀
  obtain ⟨k,hk,heq⟩ := h p _ v hv he
  have hjk : j + 2 = k := by
    have : ((j+2 : ℤ) : ℂ) = (k : ℂ) := by linear_combination 2 * heq
    exact_mod_cast this
  rw [abs_of_nonneg (by omega : 0 ≤ k)] at hk
  have h₀ : j = -1 := by omega
  obtain ⟨R⟩ := hc (by omega)
  exact Or.inr (h₀ ▸ R.circle)

end ClassicalFPP.SectionSeven.Axes
