import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeCentralizer

/-! The exchange matrices on the given pairs of axes. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing
open Axes

open OrdinaryGrading
variable {J g : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
    {Q : Matrix J J ℂ} (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ)

variable {r : ℕ} {i k : Fin r} {T : Fin r → g} {H : g} {θ s : ℂ}

open PairedLines
variable (R : PairedLines (Fin r × Bool) J) {σ y : Fin r → ℝ} {t : ℝ}
    (S : Signed R Q (fun x ↦ (σ x.1:ℂ)))

include S in
theorem signed_placement (hd : i ≠ k) (hi : Function.Injective L)
    (hc : ∀ Y, (∃ U, L U = Y) ↔ Y ∈ skewAdjointMatricesLieSubalgebra Q ∧ ⁅R.grade y,Y⁆ = 0)
    (hG : R.grade y ∈ skewAdjointMatricesLieSubalgebra Q) (p : PairAt y σ t i k)
    (hθ : θ * θ = -1) (hs : s = 1 ∨ s = -1)
    (hh : L H = s • ((σ i:ℂ) • R.block i - (σ k:ℂ) • R.block k))
    (hT : ∀ n, L (T n) = θ • R.circle n)
    (a : Fin r → ℤˣ) :
    ∃ B₀ : Placement H T a i k,
      (L (B₀.emb X))ᵀ = -(L (B₀.emb X)) ∧ (L (B₀.emb U))ᵀ = -(L (B₀.emb U)) ∧
        ∀ Z : g, R.grade (part t ∘ y) * L Z = 0 → L Z * R.grade (part t ∘ y) = 0 →
          ∀ W, ⁅Z,B₀.emb W⁆ = 0 := by
  have hh' := R.four_grading (σ := fun n ↦ (σ n:ℂ)) hd S
  have h₁ := R.four_first (σ := fun n ↦ (σ n:ℂ)) hd S
  have h₂ := R.four_second (σ := fun n ↦ (σ n:ℂ)) hd S
  rw [←R.four_part hd S p]
  refine placed L _ (R.four_inside hd S L hi p hc hG) hθ hs ?_ ?_ ?_ ?_ a
  · rw [hh',hh]
  · rw [h₁,hT]
  · rw [h₂,hT]
  intro n hi hk
  obtain ⟨h,h'⟩ := R.four_disjoint hd S hi hk
  rw [hT,Matrix.mul_smul,Matrix.smul_mul,h,h',smul_zero]
  exact ⟨rfl,rfl⟩

#print axioms signed_placement
end ClassicalFPP.SectionSeven.PlaneExchange
