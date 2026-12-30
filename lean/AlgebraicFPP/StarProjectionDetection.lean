import AlgebraicFPP.StarUnitaryDetection
import ClassicalFPP.SectionEightCoveringTorus
import ClassicalFPP.SectionEightPolarizedWeightData

/-! The first-level assertion for a polarized quaternionic orthogonal pair with its compact matrix projection. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n : ℕ} [Nontrivial (Fin n)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (J : PositiveCartan (ℂ ⊗[ℝ] g))
local notation "E" => ambientPresentation P ha

variable {D : CompactWeightData P} in
theorem star_firstLevel_of_projection
    (C : StarCoordinates D n) (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (p : DefiningProjection P C.phi)
    (hD : D.HasKillingNorm)
    (hgood : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
      letI := (E)
      letI := restrictedPresentation Q hb
      SectionThree.GoodRangeInductionIrreducibilityStatement Q)
    (sel : letI := (E); C.UnitaryPacketSelection) :
    FirstLevelAssertion ha D J :=
  star_firstLevel_of_unitary_selection ha C J K hK hP (C.diagonalTorus p) hD hgood sel

/-- The polarized real pair, together with its defining projection,
determines the compact Cartan, its positive ordering, the normalized
weight form and the two possible compact weight lattices. -/
theorem star_polarized_firstLevel
    (M : PolarizedCoordinates P n) (p : DefiningProjection P M.phi)
    (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hgood : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
      letI := (E)
      letI := restrictedPresentation Q hb
      SectionThree.GoodRangeInductionIrreducibilityStatement Q)
    (sel : letI := (E)
      ∀ (D : CompactWeightData P) (C : StarCoordinates D n),
        D.HasKillingNorm → C.phi = M.phi → C.UnitaryPacketSelection) :
    ∃ (D : CompactWeightData P) (C : StarCoordinates D n),
      D.HasKillingNorm ∧ C.phi = M.phi ∧ FirstLevelAssertion ha D J := by
  letI := (E)
  obtain ⟨D,C,hD,hφ⟩ := M.weight_data K.algebraicPoints hK
  have p' : DefiningProjection P C.phi := hφ.symm ▸ p
  exact ⟨D,C,hD,hφ,star_firstLevel_of_projection ha J C K hK hP p' hD hgood (sel D C hD hφ)⟩

end ClassicalFPP.ABPTV
