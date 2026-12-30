import SharedGK.ParabolicPairs.InductionPairs
import ClassicalFPP.SectionFiveQuaternionicCompactRealPair
import ClassicalFPP.SectionFiveQuaternionicCompactness
import ClassicalFPP.SectionFiveQuaternionicContentLeviFiniteType
import ClassicalFPP.CompactHopfIntegral

/-! The algebraic Harish–Chandra pair of the quaternionic symplectic group. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry ClassicalFPP.SectionSix
open scoped CategoryTheory.MonObj

private local instance (p q : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (p q : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q)))

attribute [instance 100] quaternionicCompactProductCoordinate_finiteType

section
local notation "B[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => Langlands.AlgebraicGeometry.points ℝ (Spec (CommRingCat.of B[r])) ℝ

private local instance (r : ℕ) : TopologicalSpace K[r] :=
  realPointsTopology (Spec (CommRingCat.of B[r]))
private local instance (r : ℕ) : IsTopologicalGroup K[r] :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of B[r]))
private local instance (r : ℕ) : T2Space K[r] :=
  realPoints_t2Space (Spec (CommRingCat.of B[r]))
private local instance (r : ℕ) : CompactSpace K[r] :=
  compactSpace_quaternionicCompactRealPoints r

/-- Rational representations of the maximal compact group are completely reducible.
The two families of real points separate the regular functions on the product. -/
theorem quaternionicCompact_isLinearlyReductive (p q : ℕ) :
    IsLinearlyReductive.{0} (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) := by
  let _ : MeasurableSpace (K[p] × K[q]) := borel _
  let _ : BorelSpace (K[p] × K[q]) := ⟨rfl⟩
  exact CompactHecke.isLinearlyReductive_of_compactPoints
    (K := K[p] × K[q]) (C := ℂ ⊗[ℝ] (B[p] ⊗[ℝ] B[q]))
    (productPointHom B[p] B[q] (CompactRealPoints.pointHom B[p]) (CompactRealPoints.pointHom B[q]))
    (continuous_productPointHom B[p] B[q] _ _ (CompactRealPoints.continuous_evaluation B[p])
      (CompactRealPoints.continuous_evaluation B[q]))
    (quaternionicCompactPair_real_points p q).1

end

/-- The pair with compact factor the complexification of $Sp(p) \times Sp(q)$. -/
abbrev quaternionicSymplecticPair (p q : ℕ) :=
  ABPTV.ambient (originalQuaternionicSymplecticCartanPair p q)
    (quaternionicCompact_isLinearlyReductive p q)

/-- Coefficients of algebraic representations in the original product coordinates. -/
instance (priority := 100) quaternionicSymplecticPresentation (p q : ℕ) :
    (originalQuaternionicSymplecticCartanPair p q).pairCoordinates.Presentation :=
  ABPTV.ambientPresentation (originalQuaternionicSymplecticCartanPair p q)
    (quaternionicCompact_isLinearlyReductive p q)

end ClassicalFPP.SectionFive
