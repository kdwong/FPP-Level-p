import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndMatrices

/-! Verification of the Lie algebra relations using the defining matrix action. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing


variable {J I : Type} [Fintype J] [DecidableEq J] {u v : J}
    (f : I ↪ J) (hu : ∀ i, u ≠ f i) (hv : ∀ i, v ≠ f i)


variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {D : Finset I}
    {H E : g} {K : I → I → g} {i j : I} {M N : I → g}
    (ρ : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (hr : Function.Injective ρ)

include hu hr in
theorem apply_row (hM : ∀ a ∈ D, ρ (M a) = symmetricUnit u (f a))
    (hK : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ρ (K a b) = skewUnit (f b) (f a)) :
    ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ c ∈ D, ⁅K a b,M c⁆ = rotated M a b c := by
  intro a ha b hb hab c hc
  apply hr
  rw [LieHom.map_lie,hK _ ha _ hb hab,hM _ hc,row_bracket f hu]
  simp only [rotated]
  split_ifs <;> simp [hM _ ha,hM _ hb]

include hu hv hr in
theorem of_matrices (huv : u ≠ v) (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j)
    (hH : ρ H = symmetricUnit u (f i) + symmetricUnit v (f j))
    (hE : ρ E = skewUnit v u)
    (hK : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ρ (K a b) = skewUnit (f b) (f a))
    (hM : ∀ a ∈ D, ρ (M a) = symmetricUnit u (f a))
    (hN : ∀ a ∈ D, ρ (N a) = symmetricUnit v (f a)) :
    Placement D H E K i j M N where
  left := hi
  right := hj
  distinct := hne
  grade := hr (by rw [hH,map_add,hM _ hi,hN _ hj])
  even₁ a ha := hr (by rw [LieHom.map_lie,hE,hM _ ha,hN _ ha,col_bracket f hu hv huv])
  even₂ a ha := hr (by rw [LieHom.map_lie,hE,hN _ ha,map_neg,hM _ ha,skew_neg,neg_lie,
    col_bracket f hv hu huv.symm])
  odd₁ := apply_row f hu ρ hr hM hK
  odd₂ := apply_row f hv ρ hr hN hK
  first a ha b hb hn := hr (by rw [LieHom.map_lie,hM _ ha,hM _ hb,map_neg,hK _ ha _ hb hn,
    first_bracket f hu hn])
  second a ha b hb hn := hr (by rw [LieHom.map_lie,hN _ ha,hN _ hb,map_neg,hK _ ha _ hb hn,
    first_bracket f hv hn])
  cross a ha b hb := hr (by rw [LieHom.map_lie,hM _ ha,hN _ hb,cross_bracket f hu hv huv]; split <;> simp [hE])

#print axioms of_matrices
end ClassicalFPP.SectionSeven.PlaneEnd
