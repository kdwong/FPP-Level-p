import AlgebraicFPP.StarProjectionDetection
import ClassicalFPP.SectionEightRealMatrixCoordinates
import ClassicalFPP.SectionEightOrdinarySelection

/-! The first-level assertion for the real matrix group and its connected double cover under ordinary unitary packet comparison. -/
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

theorem star_real_firstLevel
    (M : RealMatrixCoordinates P n) (p : DefiningProjection P M.phi)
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
        D.HasKillingNorm → C.phi = M.phi → C.OrdinaryPacketComparison) :
    ∃ (D : CompactWeightData P) (C : StarCoordinates D n),
      D.HasKillingNorm ∧ C.phi = M.phi ∧ FirstLevelAssertion ha D J := by
  letI := (E)
  apply star_polarized_firstLevel ha J M.polarized p K hK hP hgood
  intro D C hD hφ
  change C.phi = M.phi at hφ
  have hr : C.IsRealMatrix := by
    intro z
    rw [hφ,M.real]
  have p' : DefiningProjection P C.phi := hφ.symm ▸ p
  have hsel : C.OrdinaryPacketComparison := @sel D C hD hφ
  intro m hm hp F' F i j k l Q' R' Q R U V N
  exact C.packet_selection_of_ordinary hD K hK p' hr hsel
    (m := m) (hm := hm) (hp := hp) U V N

end ClassicalFPP.ABPTV
