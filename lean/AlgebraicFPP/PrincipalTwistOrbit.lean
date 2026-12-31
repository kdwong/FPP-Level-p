import SharedGK.Modules.Basic
import AlgebraicFPP.SpinOppositionSelection

/-! The orbit of the selected constituent and its Cartan twist. -/
noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 240000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)
  {c ε δ : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A}
  {S : Ray → Representations.{0} P.pairCoordinates}



open Representations
def sum_one {H E : Type} [Group H] [AddCommGroup E] [Module ℂ E] (R : Representation ℂ H E) :
    R.Equiv (Representation.directSum (fun _ : Unit ↦ R)) :=
  (Representation.Equiv.mk (ρ := Representation.directSum (fun _ : Unit ↦ R)) (σ := R)
    ((DirectSum.linearEquivFunOnFintype ℂ Unit (fun _ ↦ E)).trans
      (LinearEquiv.funUnique Unit ℂ E)) (fun _ ↦ LinearMap.ext fun _ ↦ rfl)).symm

variable (C : CartanEquivariant P)
    (Y : Ray → Representations.{0} P.pairCoordinates)
local notation "θ" => complexificationLieEquiv P.theta

theorem twice_twisted (V : Representations.{0} P.pairCoordinates) :
    Nonempty (twisted C (twisted C V) ≅ V) := by
  refine ⟨isoOfLinearEquiv (X := twisted C (twisted C V)) (Y := V)
    (LinearEquiv.refl ℂ V.V) ⟨?_,?_⟩⟩
  · intro x v
    change V.action ((θ) ((θ) x)) v = V.action x v
    rw [parabolic_complexTheta_involutive]
  · rw [twisted_coact,twisted_coact]
    exact (morphism_intertwines (𝟙 V)).2

include C in
theorem split_of_twist
    (h : Nonempty (twisted C (Y origin) ≅ Y origin) → ∀ t, Nonempty (twisted C (Y t) ≅ Y t)) :
    Nonempty (SplitData x I P K.complexPoints S Y μ) := by
  by_cases h₀ : Nonempty (twisted C (Y origin) ≅ Y origin)
  · exact ⟨{ compat := C
             ι := Unit
             V := fun _ _ ↦ (S origin).V
             summand := fun _ _ ↦ compactAt K.complexPoints (S origin)
             decomposition := sum_one _
             transport := fun _ _ _ ↦ .refl _
             Label := Unit
             label := fun _ ↦ ()
             change := fun _ _ ↦ ()
             quotient := fun t _ ↦ Y t
             selected := fun _ _ _ ↦ ⟨Iso.refl _⟩
             uniqueness := fun _ _ _ ↦ Subsingleton.elim _ _
             natural := fun t _ _ _ _ _ ↦ h h₀ t }⟩
  refine ⟨{ compat := C
            ι := Unit
            V := fun _ _ ↦ (S origin).V
            summand := fun _ _ ↦ compactAt K.complexPoints (S origin)
            decomposition := sum_one _
            transport := fun _ _ _ ↦ .refl _
            Label := Bool
            label := fun _ ↦ false
            change := fun _ b ↦ !b
            quotient := fun t b ↦ if b then twisted C (Y t) else Y t
            selected := fun _ _ _ ↦ ⟨Iso.refl _⟩
            uniqueness := ?_
            natural := ?_ }⟩
  · rintro (_|_) (_|_) ⟨e⟩
    · rfl
    · exact (h₀ ⟨e.symm⟩).elim
    · exact (h₀ ⟨e⟩).elim
    · rfl
  · rintro t _ _ _ _ (_|_)
    · exact ⟨Iso.refl _⟩
    · exact twice_twisted C (Y t)

#print axioms split_of_twist
end ClassicalFPP.SectionSeven
