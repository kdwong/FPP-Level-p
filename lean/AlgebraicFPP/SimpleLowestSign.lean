import AlgebraicFPP.SimpleCompactNormalization
import AlgebraicFPP.JointNormalization
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.HCFirstLevel

/-! The first noncompact level and normalization of a lowest type of multiplicity one. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [R : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {X : HC.{0} R.pair} {μ τ : CompactType A}

local notation "Y" => inCoordinates R X

/-- A negative direction in a neighbor for every normalization on
a multiplicity-one lowest type implies indefiniteness of the given
form on the first level. -/
theorem indefinite_of_simple_lowest_negative (K : CompactRealization A)
    (hP : P.AdjointDefinedOverReal) (hl : D.IsLowest (Y).coaction μ)
    (hm : μ.OccursOnce (Y).coaction) (hn : D.IsNeighbor μ τ)
    (hneg : ∀ G : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ, HermitianOn R X G →
      (∀ v : μ.isotypic (Y).coaction, v.val ≠ 0 → 0 < (G v v).re) →
      ∃ w : τ.isotypic (Y).coaction, (G w w).re < 0)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H) :
    IndefiniteOn H (firstLevel R D X) := by
  obtain ⟨G,hG,e,v,hv,hv'⟩ := joint_normalization R X H K hH μ hl.1
  have hsep : SeparatingPointFamily (fun p : A →ₐ[ℝ] ℝ ↦ complexPoint A p) :=
    fun u w h ↦ K.separating u w fun k ↦ h (K.point k).ofConv
  let F := (coordinateForm R X G hG).toPairForm X hP hsep
  have pts : SectionFive.CompactRealization (P.pairCoordinatesConjugation hP) := by
    letI : MeasurableSpace K.K := borel K.K
    letI : BorelSpace K.K := ⟨rfl⟩
    exact .mk K.complexPoints K.separating K.regular
      (fun k ↦ complexificationConjugation_fixed_realPoint (K.point k).ofConv)
  obtain ⟨w,hw⟩ := hneg G hG (fun u ↦
    F.positive_type_of_vector pts μ hm v hv hv' u.val u.property)
  exact indefinite_of_normalized e
    (indefinite_firstLevel R X D G hl hn ⟨v,hv,hv'⟩ ⟨w.val,w.property,hw⟩)

end ABPTV

end ClassicalFPP
