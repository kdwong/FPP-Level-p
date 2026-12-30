import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinarySubquotientEvaluation
import ClassicalFPP.SectionNinePlaneEvaluation

/-! Evaluation in a tensor product of ordinary inducing representations. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open ABPTV CategoryTheory Langlands.HarishChandra ClassicalFPP.SectionFour
open ClassicalFPP.OrdinaryInduction
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [R : P.pairCoordinates.Presentation]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (hP : EnvelopingCoaction.PreservesBracket P.pairCoordinates.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
  (M : Matrices D (m+1) false)

/-- The same family of plane coefficients on the inducing representation
works simultaneously for every compact type of every subquotient. -/
theorem plane_evaluation_of_series
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔
      P.pairCoordinates.inclusion.range.toSubmodule = ⊤)
    (hle : ∀ H : D.h, H.val.val ∈ N.parabolicData.parabolic)
    (ℓ : Fin (m+1) → ℕ)
    (Φ : Z.V →ₗ[ℂ] Signs (m+1) → (Fin (m+1) → ℕ) → ℂ)
    (hΦ : Function.Injective Φ)
    (hrot : ∀ (H : D.h) v s b, Φ
        ((pairCharacterTwist χ (N.inflationFunctor.obj Z)).action
          ⟨H.val.val,hle H⟩ v) s b =
        (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * b i)) * Φ v s b)
    (X : GK.{0} R.pair) (hs : X.IsSubquotient ((N.parameterFunctor χ hP).obj Z))
    (τ : CompactType A₀)
    (hτ : τ.Occurs (Representations.coaction (P := P.pairCoordinates) (R := R) X)) :
    let T := P.compactTypePairLift hA τ
    ∃ f : T.V →ₗ[ℂ] Signs (m+1) → (Fin (m+1) → ℕ) → ℂ, f ≠ 0 ∧
      ∀ (H : D.h) v s b, f (T.action H.val v) s b =
        (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * b i)) * f v s b := by
  intro T
  obtain ⟨f,hf,he⟩ := N.compact_evaluation (P := P) (R := R) hP χ Z ha hA hspan X hs τ hτ
  refine ⟨Φ.comp f,?_,?_⟩
  · intro hz
    apply hf
    apply LinearMap.ext
    intro v
    exact hΦ ((LinearMap.congr_fun hz v).trans (map_zero Φ).symm)
  · intro H v s b
    exact (congrArg (fun z ↦ Φ z s b) (he H.val (hle H) v)).trans (hrot H (f v) s b)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
