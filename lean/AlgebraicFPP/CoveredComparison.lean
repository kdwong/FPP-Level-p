import SharedGK.Modules.Basic
import AlgebraicFPP.Coordinates
import AlgebraicFPP.HCTheorem23
import ClassicalFPP.SectionSevenCoveredPosition

/-! Transfer through a Levi subgroup with a common central kernel. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open SectionFive

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {X : Langlands.HarishChandra.HC.{0} ρP.pair}
  {A' l : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l] [LieAlgebra ℂ l]
  {R : GKCoordinates (ℂ ⊗[ℝ] A') l} {γ : PairConjugation R}
  [L : R.Presentation] (Z : HC.{0} L.pair)


/-- A negative product of two values on a simple Harish-Chandra factor
forces indefiniteness on the ambient first level, provided the two types
occur in the indicated bottom-layer position. -/
theorem covered_factor_indefinite {μ : CompactType A} {U τ : CompactType A'}
    {η ν : Module.Dual ℂ D.h}
    (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ) (hs : Simple Z) (pts : SectionFive.CompactRealization γ)
    (pos : U.Occurs (inCoordinates L Z).coaction → τ.Occurs (inCoordinates L Z).coaction →
      SectionSeven.SpinPosition D X μ η (ν - η) (ABPTV.theorem23 P) γ (inCoordinates L Z) U τ)
    (F : (inCoordinates L Z).InvariantHermitianForm γ)
    (signs : ∃ u : U.isotypic (inCoordinates L Z).coaction, ∃ v : τ.isotypic (inCoordinates L Z).coaction,
      (F.toForm u u).re * (F.toForm v v).re < 0)
    (hdom : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (T : BottomLayerCartan D Q), T.compactDominant ν)
    (hneigh : ∃ θ, D.IsHighestWeight θ ν ∧ D.IsNeighbor μ θ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨u,v,huv⟩ := signs
  have hu : u.val ≠ 0 := by intro he; simp [he] at huv
  have hv : v.val ≠ 0 := by intro he; simp [he] at huv
  have hU : U.Occurs (inCoordinates L Z).coaction :=
    SectionFour.leviType_occurs_of_mem_isotypic ⟨U.dim,U.action,U.simple⟩ _ u.property hu
  have hτ : τ.Occurs (inCoordinates L Z).coaction :=
    SectionFour.leviType_occurs_of_mem_isotypic ⟨τ.dim,τ.action,τ.simple⟩ _ v.property hv
  apply (pos hU hτ).indefinite H hH hlow ((inCoordinates_simple L Z).mp hs)
    ((inCoordinates L Z).admissible (inCoordinates_hc L Z)) pts ⟨F,u,v,huv⟩
  · intro B _ _ Q _ T
    rw [show η + (ν - η) = ν by abel]
    exact hdom T
  rw [show η + (ν - η) = ν by abel]
  exact hneigh

end ClassicalFPP.ABPTV
