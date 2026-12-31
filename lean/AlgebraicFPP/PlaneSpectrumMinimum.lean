import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactSpectrum

/-! Lowest degree in the compact spectrum, in the two ordinary coordinate systems. -/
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
open PlaneInduction
open CompactPlane
variable {r : ℕ} {l : Fin r → ℕ} {ι : Type} [Fintype ι]

/-- A lower bound for the shifted compact norm, tested on all compact
summands with the indicated weights on the rotation torus. -/
def Minimum {E : Type} [LE E] (J : Representations.{0} A₀)
    (R : Fin r → AlgebraicGroupLieAlgebra ℂ A) (test : E → Set (Fin r → ℤ)) (δ : E) : Prop :=
  ∀ v, Spectrum J R (test v) → δ ≤ v

def exchangeTest (u : ι → Fin r) (i k : Fin r) (v : ℤ) : Set (Fin r → ℤ) :=
  { z | ∃ A B p q : ℤ, ExchangeWeight A B p q ∧ |p| = |z i| ∧ |q| = |z k| ∧
    (A+2)^2+B^2 + cost u z ≤ v }

def oddTest (u : ι → Fin r) (i : Fin r) (b : ℕ) (v : ℝ) : Set (Fin r → ℤ) :=
  { z | ∃ (m : Fin b → ℕ) (w σ : ℝ), (∀ h : 0 < b, |σ| ≤ m ⟨0,h⟩ + (1/2:ℝ)) ∧
    |w+σ| = |(z i:ℝ)| ∧ w^2 + oddNorm m + cost u z ≤ v }

variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)
    (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))
local notation "R" => F₀.parabolicData.compact.tangent ∘ T


variable {u : ι → Fin r} {i k : Fin r} {b : ℕ} {s t : ℤ} {q : ℝ} {y : ι → ℤ}

theorem exchange_minimum (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1)
    (hs : Strings l (T₁)) (h : PlaneExchange.Least (T₁) u i k s t y) :
    Minimum (J₀) (R) (exchangeTest u i k) ((s+2)^2+t^2 + ∑ j, (y j)^2) := by
  intro v hv
  obtain ⟨z,⟨A,B,p,q,hab,hp,hq,he⟩,hz⟩ := visible_of_spectrum F₀ hb χ D T hF hχ hs hv
  exact (h z hz A B p q hab hp hq).trans he

theorem odd_minimum (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1)
    (hs : Strings l (T₁)) (h : PlaneEnd.LeastSpin (T₁) u i b q y) :
    Minimum (J₀) (R) (oddTest u i b) (q^2 + oddNorm (b := b) 0 + ((∑ j, (y j)^2 : ℤ):ℝ)) := by
  intro v hv
  obtain ⟨z,⟨m,w,σ,hm,hw,he⟩,hz⟩ := visible_of_spectrum F₀ hb χ D T hF hχ hs hv
  exact (h z hz m w σ hm hw).trans he

#print axioms exchange_minimum
#print axioms odd_minimum
end PlaneRotation
end ClassicalFPP.SectionSeven
