import AlgebraicFPP.UnitaryZeroInducingTrace
import AlgebraicFPP.UnitaryBlockCompactSubgroup
import AlgebraicFPP.ScalarTraceUnitarity
import AlgebraicFPP.UnitaryPrincipalCompact
import AlgebraicFPP.Symplectic.LocalDecomposition

/-! Unitarity at vanishing split exponent for the block Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open CompactMultiplicity

/-- Unitarity of the actual normalized principal series on the Levi
when each split exponent vanishes. No finite generation of the full
induced representation is needed. -/
theorem principal_unitary_zero (hzero : ∀ i, d.splitExponent i = 0)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    Z.IsUnitarizable Q.blockRealForm := by
  letI : FiniteDimensional ℂ g := FiniteDimensional.of_injective C.lie.toLinearMap C.lie.injective
  obtain ⟨H,hH,p₀,hc,hs,hp⟩ := Q.block_compact_subgroup
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨f,ha,hf⟩ := Q.principal_scalar_evaluation Z hZ
  obtain ⟨t⟩ := Q.block_trace_coordinates
  refine unitarizable_of_scalar_trace (Z := Z) Q.blockRealForm p₀ hc hs hp f hf
    (LieSubalgebra.inclusion Q.borel_le).range t ?_
  intro U
  obtain ⟨x,hx⟩ := U.property
  obtain ⟨y,hy⟩ := Q.real_borel U.val U.property
  refine ⟨Q.inducingDifferential y,Q.inducingDifferential x,
    Q.inducing_trace_zero hzero U x y hx hy,?_,?_⟩
  · rw [← hy]
    exact ha y
  rw [← hx]
  exact ha x

/-- In particular every finite set of vectors belongs to a finite
sum of simple direct summands of the principal series. -/
theorem principal_semisimple_zero (hzero : ∀ i, d.splitExponent i = 0)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    Z.LocallyFiniteSum := by
  refine locallyFiniteSum_of_unitary Q.leviPairPresentation.separates
    (Q.principal_unitary_zero hzero Z hZ) ?_
  intro V _ _ _ c
  exact finite_hom_finite_source Z.coaction (Q.principal_compact_evaluation Z hZ).1 V c

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
