import AlgebraicFPP.SphericalEvaluation
import AlgebraicFPP.SphericalFunctions

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]

namespace SectionNine.CompactInduction
open RationalComodule SectionTen WithConv SphericalInduction.CompactPicture
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

variable {M M' : Subgroup R.K} {X Y : GK.{0} R.pair}
  (G : CompactInduction R M' Y) (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

theorem value_point (v : X.V) (p : Points (B₀)) :
    F.value (atPoint p.ofConv (Representations.coaction (P := P) (R := R) X) v) =
      p.ofConv (F.embed v) := by
  obtain ⟨k,rfl⟩ := R.pointsEquiv.surjective p
  change F.value (atPoint (R.point k) (Representations.coaction (P := P) (R := R) X) v) = _
  rw [← R.action_apply,Representations.action_coaction]
  exact F.value_at k v

/-- On a constant vector in the first factor the mixed matrix coefficient
is the regular function representing the second vector. -/
theorem mixed_constant (γ : CoordinateConjugation (ℂ ⊗[ℝ] A)) (w : X.V) :
    mixedEvaluationCoefficient γ R.separates
      (Representations.coaction (P := P) (R := R) Y)
      (Representations.coaction (P := P) (R := R) X)
      G.value F.value lineForm G.spherical w = F.embed w := by
  apply R.separates
  intro p
  let t : Points (B₀) := toConv p
  change t.ofConv _ = t.ofConv _
  rw [mixedEvaluationCoefficient_atPoint,G.value_point,F.value_point,G.spherical_embed,map_one]
  change conj (1 : ℂ) * t.ofConv (F.embed w) = _
  rw [map_one,one_mul]

/-- The pairing on compact realizations obtained by integration of
mixed coefficients. The two inducing subgroups may differ. -/
def mixedPair (γ : CoordinateConjugation (ℂ ⊗[ℝ] A))
    (y : Module.Dual ℂ (ℂ ⊗[ℝ] A)) : Y.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ :=
  GKCoordinates.algebraicMixedEvaluationForm (P := P) Y X γ R.separates
    G.value F.value lineForm y

theorem mixedPair_row (γ : CoordinateConjugation (ℂ ⊗[ℝ] A))
    (y : Module.Dual ℂ (ℂ ⊗[ℝ] A)) (w : X.V) :
    G.mixedPair F γ y G.spherical w = y (F.embed w) :=
  congrArg y (G.mixed_constant F γ w)

end SectionNine.CompactInduction
end ClassicalFPP
