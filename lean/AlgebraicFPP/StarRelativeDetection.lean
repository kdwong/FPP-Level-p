import AlgebraicFPP.StarOrdinaryDetection
import ClassicalFPP.SectionEightRelativeSeries

/-! The quaternionic orthogonal first-level assertion from ordinary unitary induction and good-range simplicity. -/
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
  (K : CompactRealization A)
  (J : PositiveCartan (ℂ ⊗[ℝ] g))
local notation "E" => ambientPresentation P (CompactRealization.linearlyReductive K)

theorem star_firstLevel_of_relative_series
    (M : RealMatrixCoordinates P n) (p : DefiningProjection P M.phi)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hgood : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
      letI := (E)
      letI := restrictedPresentation Q hb
      SectionThree.GoodRangeInductionIrreducibilityStatement Q)
    (sel : letI := (E)
      ∀ (D : CompactWeightData P) (C : StarCoordinates D n),
        D.HasKillingNorm → C.phi = M.phi → C.RelativeSeries) :
    ∃ (D : CompactWeightData P) (C : StarCoordinates D n),
      D.HasKillingNorm ∧ C.phi = M.phi ∧ FirstLevelAssertion K.linearlyReductive D J := by
  letI := (E)
  apply star_real_firstLevel K.linearlyReductive J M p K hK hP hgood
  intro D C hD hφ
  have hr : C.IsRealMatrix := by
    intro z
    rw [hφ,M.real]
  have p' : DefiningProjection P C.phi := hφ.symm ▸ p
  have hsel : C.RelativeSeries := @sel D C hD hφ
  have hind : C.InducedPacketComparison := by
    intro m hm hp F' F i j k l Q' R' Q R U V N
    exact C.induced_of_relative_series hD K hK p' hr hsel
      (m := m) (hm := hm) (hp := hp) U V N
  intro m hm hp F' F i j k l Q' R' Q R U V N
  exact C.ordinary_of_induced_packet hind (m := m) (hm := hm) (hp := hp) U V N

end ClassicalFPP.ABPTV
