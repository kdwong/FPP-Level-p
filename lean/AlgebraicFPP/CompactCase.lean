import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.DominantParameter
import AlgebraicFPP.CompactInduction
import AlgebraicFPP.HCTheorem23

/-! The compact case of Theorem 1.1. A violation on any Cartan
gives a nonempty full root system and hence a proper inducing Borel. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace ABPTV

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

variable (hall : P.k = ⊤)

open CategoryTheory Langlands.HarishChandra RationalComodule
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (J : PositiveCartan (ℂ ⊗[ℝ] g))

include hall in
theorem compact_firstLevel (hD : D.HasKillingNorm)
    (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
    (hk : ∀ e : ℂ ⊗[ℝ] A, e * e = e → e = 0 ∨ e = 1)
    (hi : GoodRangeSimple (P := P) ha) : FirstLevelAssertion ha D J := by
  intro X H Λ hs _ _ hno hout
  letI := ambientPresentation P ha
  obtain ⟨η,hη,_⟩ := PositiveCartan.existsUnique_dominantParameter (D.fullOfCompact hall) Λ
  obtain ⟨a,_⟩ := (PositiveCartan.outside_iff_of_same_character hη).mpr hout
  exact (hno (D.compactBorel_realization hall hD ⟨a⟩ ha K hP hk hi (theorem23 P) X hs)).elim

end ABPTV
end ClassicalFPP
