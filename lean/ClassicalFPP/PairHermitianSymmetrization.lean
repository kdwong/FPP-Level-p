import ClassicalFPP.PairInvariantHermitianDual

noncomputable section

open CategoryTheory
open ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P) (γ : PairConjugation P)
  (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => restrictedHermitianDual X γ hB hP
local notation "E" => restrictedHermitianEvaluation X γ hB hP
local notation "tr" => restrictedHermitianTranspose γ hB hP

/-- A single invariant Hermitian form agrees with the pairing of a dual
morphism on every subspace on which that pairing is Hermitian. -/
theorem exists_invariantHermitianForm_of_hermitianPairings (f : X ⟶ D) :
    ∃ H : X.InvariantHermitianForm γ, ∀ v w : X.V,
      conj (E (linearMap f v) w) = E (linearMap f w) v →
      H.toForm v w = E (linearMap f w) v := by
  let k := (2 : ℂ)⁻¹ • (f + tr f)
  have he (v w : X.V) :
      E (linearMap k w) v =
        (2 : ℂ)⁻¹ * (E (linearMap f w) v + conj (E (linearMap f v) w)) := by
    simp only [k, linearMap_smul, linearMap_add, LinearMap.smul_apply, LinearMap.add_apply,
      map_smul, map_add, restrictedHermitianTranspose_evaluation, smul_eq_mul]
  have hk : tr k = k := by
    apply hom_ext
    apply LinearMap.ext
    intro w
    apply restrictedHermitianEvaluation_injective X γ hB hP
    apply LinearMap.ext
    intro v
    rw [restrictedHermitianTranspose_evaluation, he, he]
    simp only [map_mul, map_inv₀, map_ofNat, map_add, starRingEnd_self_apply]
    rw [add_comm]
  refine ⟨invariantHermitianFormOfFixedDualMap X γ hB hP k hk, ?_⟩
  intro v w h
  change E (linearMap k w) v = E (linearMap f w) v
  rw [he, h]
  ring

end ClassicalFPP.Representations
