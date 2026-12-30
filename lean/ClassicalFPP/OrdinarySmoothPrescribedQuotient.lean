import SharedGK.Modules.Basic
import ClassicalFPP.OrdinarySmoothLieEquivalence
import ClassicalFPP.OrdinaryCohomologicalComparison

/-! A prescribed quotient on the space of normalized smooth sections. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP.CompactSections Langlands.RealCoveringGroups Representation WithConv
open scoped ContDiff Manifold

namespace ClassicalFPP.CartanPair

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable {D G EG HG V : Type} [Group D] [Group G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace G] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

variable
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} M)
    {K : Type} [Group K] (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (p : D →* G) (k : K →* G) (σ : Representation ℂ D V) (a : Z.V →ₗ[ℂ] V)
    (Γ : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] Module.End ℂ
      (smoothCompactFiniteSections (IG := IG) p k σ).toSubmodule)

/-- A prescribed ordinary quotient gives a smooth quotient with the
same image and with the same values on the ordinary module. -/
theorem normalizedSmoothQuotient_of_prescribed
    (Y : Representations.{0} P.pairCoordinates)
    (hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (P := P) Y
      ((N.parameterFunctor χ P.preservesBracket).obj Z))
    (h : HasNormalizedLieEquivalence (IG := IG) P M N χ Z ε p k σ a Γ) :
    HasNormalizedSmoothQuotient (IG := IG) P M N χ Z ε p k σ a Γ Y :=
  hq.2.elim fun q hsurj ↦
    normalizedSmoothQuotient_of_equivalence (IG := IG) P M N χ Z ε p k σ a Γ h Y q hsurj

end ClassicalFPP.CartanPair
