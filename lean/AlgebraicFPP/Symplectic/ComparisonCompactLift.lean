import AlgebraicFPP.Symplectic.MatchedCompactAction
import ClassicalFPP.OrdinaryCohomologicalComparison
import ClassicalFPP.ParameterCompactIdentifications

/-! Common compact lifts for the outer family of ordinary inductions. -/
noncomputable section
open CategoryTheory LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
universe u

variable {A₀ B C E g₀ m h a : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [CommRing E] [HopfAlgebra ℂ E]
  [LieRing m] [LieAlgebra ℂ m] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup a] [Module ℂ a]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

namespace ComparisonData

variable {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {M : GKCoordinates C m} [M.Presentation]
  {H : GKCoordinates E h} [H.Presentation] (D : ComparisonData Q M H a)


local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => D.outer
local notation "p" => D.outer.parabolicData.parabolic
local notation "νSpace" => Module.Dual ℂ a

abbrev MatchedCompact
    (Z : Representations.{u} M) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (pr : g →ₗ[ℂ] a) (z : νSpace) : Prop :=
    let X (ν : νSpace) := D.ordinaryFrom Z ν
    let e (ν : νSpace) := (N).parameterEvaluation P.preservesBracket (D.outerSplit.character ν) Z
    ∃ f : ∀ ν : νSpace, U →ₗ[ℂ] (X ν).V,
      (∀ ν, (f ν).rTensor A ∘ₗ c.coact = (X ν).coact ∘ₗ f ν ∧ (e ν).comp (f ν) = F) ∧
      ∀ (ν : νSpace) (v : ℂ) (Y : g) (u : U),
        let ν' := ν + v • z
        e ν' ((X ν').action Y (f ν' u)) - e ν ((X ν).action Y (f ν u)) =
          (v * z (pr Y)) • F u

theorem matched_compact (pr : g →ₗ[ℂ] a)
    (hpr : ∀ x : p, D.outerSplit.projection x = pr x.val)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} M) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (hL : ∀ ν : νSpace, P.EvaluationLifts M (N) Z (D.outerSplit.character ν) c F)
    (z : νSpace) (hz : ∀ Y : P.k, z (pr Y.val) = 0) :
    D.MatchedCompact Z c F pr z := by
  have hs : (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ := by
    rw [P.range_eq_fixed]
    exact hspan
  refine matched_compact_lifts (N) P.preservesBracket D.outerSplit pr
    hpr hs Z c F hL z ?_
  intro D₀
  exact hz ⟨P.inclusion D₀, by
    rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
    exact P.inclusion.mem_range_self D₀⟩

end ComparisonData
end ClassicalFPP.OrdinaryInduction
