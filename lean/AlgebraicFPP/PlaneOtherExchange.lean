import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherCommutation
import AlgebraicFPP.PlaneExchangeCoordinates

/-! The exchange on a centralizer with exactly two equal absolute axes. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]


namespace PlaneRotation
open OrdinaryGrading OrdinaryGrading.PairedLines Matrix LieAlgebra
open scoped Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {r : ℕ} {Θ : Matrix J J ℂ}
    {R : PairedLines (Fin r × Bool) J} {y z : Fin r → ℝ} {θ : ℂ}
    {V : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {T : Fin r → g} {U : Finset (Fin r)}

open PlaneExchange

def others (i k : Fin r) : Finset (Fin r) := Finset.univ.filter fun n ↦ n ≠ i ∧ n ≠ k
@[simp] theorem mem_others (n i k : Fin r) : n ∈ others i k ↔ n ≠ i ∧ n ≠ k :=
  by simp [others]

theorem skew_grade (S : Signed R Θ 1) (y : Fin r → ℝ) :
    R.grade y ∈ skewAdjointMatricesLieSubalgebra Θ := by
  apply (skewAdjointMatricesLieSubalgebra Θ).toSubmodule.sum_mem
  intro n _
  apply Submodule.smul_mem
  rw [←R.two_scalar S n]
  exact (Signed.two R S n).pair.frame.member _

def signColumns (S : Signed R Θ 1) {σ : Fin r → ℝ} (hs : ∀ n, σ n * σ n = 1) :
    Signed R Θ (fun x ↦ (σ x.1:ℂ)) :=
  {S with hs := fun x ↦ by exact_mod_cast (hs x.1)}

variable {i k : Fin r} {H : g} {s : ℂ} {σ : Fin r → ℝ} {t : ℝ}

theorem place (C : PlaneCoordinates A₀ V T R Θ θ y) (S : Signed R Θ 1)
    (ht : θ*θ = -1) (hd : i ≠ k)
    (hu : ∀ n ∈ others i k, Isolated y n)
    (hσ : ∀ n, σ n * σ n = 1) (p : PairAt y σ t i k) (hs : s = 1 ∨ s = -1)
    (hh : V H = s • ((σ i:ℂ) • R.block i - (σ k:ℂ) • R.block k))
    (hk : ∀ X, (V X)ᵀ = -V X → X ∈ A₀.inclusion.range)
    (a : Fin r → ℤˣ) :
    ∃ B₀ : Placement H T a i k, B₀.emb PlaneExchange.X ∈ A₀.inclusion.range ∧
      B₀.emb PlaneExchange.U ∈ A₀.inclusion.range ∧
        ∀ Z ∈ supported V R (others i k), ∀ W, ⁅Z,B₀.emb W⁆ = 0 := by
  obtain ⟨B₀,hx,hw,he⟩ := signed_placement V R (signColumns S hσ) hd C.faithful
    C.range (skew_grade S y) p ht hs hh C.rotation a
  refine ⟨B₀,hk _ hx,hk _ hw,fun Z hz ↦ ?_⟩
  have eq (n) (hn : n ∈ others i k) : part t (y n) = 0 := by
    obtain ⟨h,h'⟩ := (mem_others _ _ _).mp hn
    simp [part,p.pair,h,h']
  obtain ⟨h,h'⟩ := exchange_other C hu hz (z := part t ∘ y) eq
  exact he Z h h'

#print axioms place
end PlaneRotation
end ClassicalFPP.SectionSeven
