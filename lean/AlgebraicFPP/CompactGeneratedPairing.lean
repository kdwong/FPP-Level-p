import SharedGK.Modules.Basic
import ClassicalFPP.PairHermitianDualExact
import ClassicalFPP.PairHermitianComparisonImage

noncomputable section

open CategoryTheory Opposite TauCeti.Comodule WithConv ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "C" => fun X ↦ conjugateModule X γ hB
local notation "e" => fun X ↦ ConjugateSpace.of (Langlands.HarishChandra.GK.V X)
local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "ev" => fun X ↦ restrictedHermitianEvaluation X γ hB hP

/-- Pulling a pairing back along a homomorphism of pair modules
corresponds to precomposing in both variables. -/
theorem exists_pullback_pairing {G W : Representations.{u} P} (k : G ⟶ W)
    (f : W ⟶ (D).obj (op W)) :
    ∃ F : G ⟶ (D).obj (op G), ∀ u v : G.V,
      ev G (linearMap F v) u = ev W (linearMap f (linearMap k v)) (linearMap k u) := by
  refine ⟨k ≫ f ≫ (D).map k.op, fun u v ↦ ?_⟩
  simp only [linearMap_comp, LinearMap.comp_apply]
  exact restrictedHermitianDualFunctor_evaluation γ hB hP k (linearMap f (linearMap k v)) u

end ClassicalFPP.Representations

set_option quotPrecheck false
set_option maxHeartbeats 830000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.CartanPair

open ClassicalFPP.Representations

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] (hreal : P.AdjointDefinedOverReal)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)
local notation "γ" => P.pairCoordinatesConjugation hreal
local notation "γK" => P.compactLiePairConjugation hA hreal
local notation "D" => restrictedHermitianDualFunctor γ hA P.preservesBracket
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀)
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

variable {W I S X : Representations.{u} P.pairCoordinates}
  (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]

local notation "M" Y => (T ⟶ (R).obj Y)
local notation "ev" => restrictedHermitianEvaluation W γ hA P.preservesBracket


/-- A generating set of compact types on which a quotient map
is injective suffices to descend the pullback pairing. -/
theorem exists_form_on_generated_quotient
    {G Y : Representations.{u} P.pairCoordinates}
    (hred : IsLinearlyReductive.{u} A) (k : G ⟶ W) (q : G ⟶ Y)
    (hq : Function.Surjective (linearMap q)) (f : W ⟶ (D).obj (op W))
    (hgen : P.ComparisonGeneratedByCompactTypes hreal hA q) :
    ∃ H : Y.InvariantHermitianForm γ,
      ∀ u v : G.V, star (ev (linearMap f (linearMap k u)) (linearMap k v)) =
          ev (linearMap f (linearMap k v)) (linearMap k u) →
        H.toForm (linearMap q u) (linearMap q v) =
          ev (linearMap f (linearMap k v)) (linearMap k u) := by
  obtain ⟨F,hF⟩ := exists_pullback_pairing γ hA P.preservesBracket k f
  obtain ⟨H,hH⟩ := P.exists_hermitianForm_on_quotient_of_compactGenerators
    hreal hA hred q hq F hgen
  refine ⟨H,fun u v huv ↦ ?_⟩
  have hh := hH u v
  rw [hF v u,hF u v] at hh
  exact hh huv

end ClassicalFPP.CartanPair
