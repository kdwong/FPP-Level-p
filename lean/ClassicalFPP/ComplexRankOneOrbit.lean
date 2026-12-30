import ClassicalFPP.ComplexRankOnePolar
import Mathlib.Tactic.LinearCombination

/-! The two polar identities for an adjoint translate. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

variable [Fintype ι]

/-- An adjoint transformation carrying both distinguished vectors,
as well as their inverse images, into their respective rows. -/
structure Orbit (σ : Module.End ℂ g) : Prop where
  isometry : ∀ X Y, B (σ X) (σ Y) = B X Y
  bracket : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆
  pos : L.InPositive (σ E)
  neg : L.InNegative (σ F)
  pos_preimage : ∃ X, L.InPositive X ∧ σ X = E
  neg_preimage : ∃ X, L.InNegative X ∧ σ X = F

variable {L} {σ : Module.End ℂ g} {S Z : g}

theorem Orbit.mixed (o : L.Orbit σ) :
    ∑ i, (-B (L.fp i) (σ E)) * B (L.ep i) (σ F) =
      (1 - B F (σ E)) * (1 - B E (σ F)) - (1 - B F (σ E)) - (1 - B E (σ F)) := by
  have h := o.pos.eval (σ F)
  rw [o.isometry,L.pair] at h
  simp only [neg_mul,Finset.sum_neg_distrib]
  linear_combination h

theorem Orbit.first (o : L.Orbit σ) (hs : L.Commutes (S-A))
    (hz : Z ∈ nonnegativeAdjointSubalgebra S) :
    B ⁅L.correction (σ Z),F⁆ (σ E) =
      (1 - B F (σ E)) * (B F (σ Z) + B E Z) := by
  obtain ⟨V,hv,hV⟩ := o.neg_preimage
  have h₁ : B ⁅σ E,F⁆ (σ Z) = B ⁅E,V⁆ Z := by
    rw [← hV,← o.bracket,o.isometry]
  have h₂ : B E V = B F (σ E) := by rw [← o.isometry E V,hV,L.symm]
  have h₃ : B V Z = B F (σ Z) := by rw [← o.isometry V Z,hV]
  rw [o.pos.correction,o.isometry,h₁,hv.parabolic hs hz,h₂,h₃]
  ring

theorem Orbit.second (o : L.Orbit σ) (hs : L.Commutes (S-A))
    (hz : Z ∈ nonnegativeAdjointSubalgebra S) :
    B ⁅L.correction (σ Z),E⁆ (σ F) =
      (1 - B E (σ F)) * (B E (σ Z) + B F Z) := by
  obtain ⟨U,hu,hU⟩ := o.pos_preimage
  have h₁ : B ⁅E,σ F⁆ (σ Z) = B ⁅U,F⁆ Z := by
    rw [← hU,← o.bracket,o.isometry]
  have h₂ : B F U = B E (σ F) := by rw [← o.isometry F U,hU,L.symm]
  have h₃ : B U Z = B E (σ Z) := by rw [← o.isometry U Z,hU]
  rw [o.neg.correction,o.isometry,h₁,hu.parabolic hs hz,h₂,h₃]
  ring

end ComplexRankOne
end ClassicalFPP
