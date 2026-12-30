import SharedGK.Modules.Basic
import AlgebraicFPP.AdditiveStableDecomposition
import AlgebraicFPP.PlaneCoefficientRestriction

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
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices

variable {M : Matrices D (m+1) false}


open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation] (N : NormalizedData P.pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (e : Module.Basis (PlaneSigns (m+1) × (Fin (m+1) → ℕ)) ℂ Z.V)
    (ha : PlaneSigns.PlaneActions Z e)
    (hle : ∀ H : D.h, H.val.val ∈ N.parabolicData.parabolic)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤)

include ha hspan in
/-- Restricting the full system of plane representations splits ordinary
induction according to the determinant of the orientation changes. -/
theorem paired_series_of_planes (ℓ : Fin (m+1) → ℕ)
    (hact : ∀ (H : D.h) (s : PlaneSigns (m+1)) (a : Fin (m+1) → ℕ),
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action
        ⟨H.val.val,hle H⟩ (e (s,a)) =
      (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * a i)) • e (s,a))
    (X : GK.{0} R.pair)
    (hx : X.IsSubquotient ((N.parameterFunctor χ P.preservesBracket).obj Z)) :
    M.IsPairedPlaneSubquotient (R := R) ℓ X := by
  obtain ⟨E,he,h₁,h₂,h₃⟩ := additive_stable_decomposition Z (ha.part false)
    (ha.part true) (PlaneSigns.complementary e) (N.parameterFunctor χ P.preservesBracket)
  refine ⟨E,he,?_,?_,h₂.symm ▸ hx⟩
  · rw [h₁]
    exact plane_series_of_part (M := M) N χ Z e ha hle hspan false ℓ
      (fun H s a ↦ hact H (PlaneSigns.sector false s) a)
  · rw [h₃]
    refine plane_series_of_part (M := M.otherOrientation) N χ Z e ha hle hspan true ℓ ?_
    intro H s a
    refine (hact H (PlaneSigns.sector true s) a).trans ?_
    apply congrArg (fun c : ℂ ↦ c • e (PlaneSigns.sector true s,a))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change M.q H i * lastSign s.val i * _ = lastSign (M.q H) i * s.val i * _
    rw [lastSign_apply, lastSign_apply]
    split <;> simp

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
