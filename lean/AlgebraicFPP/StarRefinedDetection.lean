import AlgebraicFPP.StarRefinedSeries
import AlgebraicFPP.StarSignature
import ClassicalFPP.SectionEightRealMatrixCoordinates
import ClassicalFPP.SectionEightCoveringTorus
import ClassicalFPP.SectionEightPolarizedWeightData

/-! First-level detection for the quaternionic orthogonal groups. -/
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

/-- The first-level assertion for the real orthogonal matrix coordinates
and their connected spin cover. The only unitary inputs concern the
ordinary groups and the principal series of their block Levis. -/
theorem star_firstLevel_of_block_induction
    (M : RealMatrixCoordinates P n) (p : DefiningProjection P M.phi)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hgood : GoodRangeSimple (P := P) K.linearlyReductive) (hu : UnitaryInductionInputs) :
    ∃ (D : CompactWeightData P) (C : StarCoordinates D n),
      D.HasKillingNorm ∧ C.phi = M.phi ∧ FirstLevelAssertion K.linearlyReductive D J := by
  letI := (E)
  obtain ⟨D,C,hD,hφ⟩ := M.polarized.weight_data K.algebraicPoints hK
  change C.phi = M.phi at hφ
  have hr : C.IsRealMatrix := by
    intro z
    rw [hφ,M.real]
  have p' : DefiningProjection P C.phi := hφ.symm ▸ p
  exact ⟨D,C,hD,hφ,star_firstLevel K.linearlyReductive C J K hK (C.diagonalTorus p') hD hgood
    (starSeries_of_refined_chains K.linearlyReductive C J K hK hP hD p' hr hu)⟩

end ClassicalFPP.ABPTV
