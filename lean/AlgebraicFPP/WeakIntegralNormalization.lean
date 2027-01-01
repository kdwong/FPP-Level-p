import SharedGK.Modules.Basic
import AlgebraicFPP.WeakIntegralFamily

/-! Scalar normalization and restriction of a weak standard integral. -/

noncomputable section
open Module Filter MeasureTheory
open scoped Topology Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

namespace ClassicalFPP.OrdinaryInduction.WeakIntegral

variable {K N : Type} [MeasurableSpace N]
    {X Y V X' Y' V' : Type}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y']
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']


variable {μ : Measure N} {a : ℂ}
  {S : Family K μ a X Y V} {T : Family K μ a X' Y' V'}
  {i : V →ₗ[ℂ] V'} {j : X →ₗ[ℂ] X'} {j' : Y →ₗ[ℂ] Y'}

/-- An element of the compact type chosen to normalize both maps.
No normalization on the other compact types is prescribed. -/
def OnCopy (S : Family K μ a X Y V) (T : Family K μ a X' Y' V')
    (j : X →ₗ[ℂ] X') (j' : Y →ₗ[ℂ] Y') : Prop :=
  ∃ x y, j' y ≠ 0 ∧
    (∀ᶠ z in 𝓝 a, S.op z x = y) ∧ (∀ᶠ z in 𝓝 a, T.op z (j x) = j' y)

theorem OnCopy.normalization (h : OnCopy S T j j') (e : Pointwise S T i j j') :
    T.scalar =ᶠ[𝓝 a] S.scalar := by
  obtain ⟨x,y,hy,hx,hj⟩ := h
  obtain ⟨k,l,hl,hk⟩ : ∃ k, ∃ l ∈ T.tests, l (T.output k (j' y)) ≠ 0 := by
    by_contra! hc
    apply hy
    apply T.separate
    intro k l hl
    rw [map_zero,map_zero]
    exact hc k l hl
  apply e.scalar x k hl
  filter_upwards [hx,hj] with z es et
  rw [es,et]
  exact ⟨rfl,hk⟩

theorem OnCopy.restriction (h : OnCopy S T j j') (e : Pointwise S T i j j') :
    (T.op 0).comp j = j'.comp (S.op 0) :=
  LinearMap.ext (e.specialize (h.normalization e))

theorem Pointwise.at_endomorphism {q : V →ₗ[ℂ] V}
    {u : X →ₗ[ℂ] X} {v : Y →ₗ[ℂ] Y} (e : Pointwise S S q u v) :
    (S.op 0).comp u = v.comp (S.op 0) :=
  LinearMap.ext (e.specialize (Filter.EventuallyEq.refl _ _))

#print axioms OnCopy.normalization
#print axioms OnCopy.restriction
#print axioms Pointwise.at_endomorphism
end ClassicalFPP.OrdinaryInduction.WeakIntegral
