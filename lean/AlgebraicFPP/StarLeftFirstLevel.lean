import AlgebraicFPP.StarClassifiedDetection
import AlgebraicFPP.UnitarySummandTheorem
import AlgebraicFPP.LeftMain
import AlgebraicFPP.LeftGoodRange

/-! The real orthogonal group of quaternionic type and its connected cover. -/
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

/-- The first-level assertion for the defining projection, with left
induction in degree S and the left simplicity theorem for this pair. -/
theorem star_left_firstLevel
    (M : RealMatrixCoordinates P n) (p : DefiningProjection P M.phi)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hgood : LeftGoodRangeIrreducibility (P := P) K.linearlyReductive) :
    ∃ (D : CompactWeightData P) (C : StarCoordinates D n),
      D.HasKillingNorm ∧ C.phi = M.phi ∧ LeftFirstLevelAssertion K.linearlyReductive D J := by
  obtain ⟨D,C,hn,hφ,hf⟩ := star_firstLevel_of_summands K J M p hK hP
    (goodRangeSimple_of_left K.linearlyReductive hgood) unitary_summand_inputs
  exact ⟨D,C,hn,hφ,(leftFirstLevelAssertion_iff K.linearlyReductive D J).mpr hf⟩

end ClassicalFPP.ABPTV
