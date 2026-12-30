import ClassicalFPP.SplitFlagPlaneNormalization
import ClassicalFPP.SectionFourPlaneDiscreteFrame
import ClassicalFPP.SectionFourCentralOrdinaryExtremalCoordinate

/-! The active rotation in the compact coordinates of the ordinary Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

section Planes

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hp : 0 < s)
  (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "r" => m + 1
local notation "G" => centralOriginalCartanGeometry s hs hp η hη hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation
local notation "L" => centralOrdinaryLineIndices (n := r) s
local notation "P₀" => originalSymplecticCartanPair r
local notation "I₀" => centralOriginalInductionGeometry s hs hp η hη hlen hform
local notation "Fib" => fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
local notation "coords" => centralLinearLeviCoordinates s hs hp η hη hlen hform
local notation "Pℓ" => centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform

open RealPlane

local notation "A" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
local notation "label" => centralSplitAxis s hs

/-- The simultaneous signed eigenspaces of the associated flag are
exactly the signed blocks in the chosen frame. -/
theorem centralOrdinaryFrame_blocks
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (d : Fin r → ℝ)
    (hd : ∀ i k, OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val k ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d k)
    (i k : Fin r ⊕ Fin r) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d k ↔
        Sum.map label label i = Sum.map label label k := by
  rw [← hd, centralOrdinaryGrading_signed_eq_iff hs hp η hη hlen hform J x hx]
  cases i <;> cases k <;> simp [centralRegularSplitSameBlock]

private theorem planePoint_matrix (k : Fin s) (q : O →ₐ[ℂ] ℂ)
    (hq : q.comp (centralOrdinaryPlaneIsotropicCoordinate s hs
      (centralOrdinaryPairedAxis s hs k) k.isLt).toAlgHom =
        planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal k k)) :
    planeIsotropicChangeInverse *
      (centralOrdinaryPlaneCompactCoefficient s hs (centralOrdinaryPairedAxis s hs k) k.isLt).map q *
        planeIsotropicChange =
        planeOrthogonalGenericMatrix.map
          (planeOrthogonalDiagonalPoint (Units.mk0 2 (by norm_num))) := by
  have h := congrArg (fun M ↦ M.map q)
    (centralOrdinaryPlaneIsotropicCoordinate_matrix s hs (centralOrdinaryPairedAxis s hs k) k.isLt)
  rw [Matrix.map_mul, Matrix.map_mul] at h
  have scalar (M : Matrix (Fin 2) (Fin 2) ℂ) : (M.map (algebraMap ℂ O)).map q = M :=
    Matrix.ext fun _ _ ↦ q.commutes _
  rw [scalar, scalar] at h
  apply h.symm.trans
  change planeOrthogonalGenericMatrix.map (q.comp (centralOrdinaryPlaneIsotropicCoordinate s hs
    (centralOrdinaryPairedAxis s hs k) k.isLt).toAlgHom) = _
  rw [hq, centralOrdinarySinglePlaneDiagonal, if_pos rfl]

/-- The compact point acts by the prescribed isotropic rotation on
the indicated plane of the split flag and trivially on the other blocks. -/
theorem centralOrdinaryFrame_rotation
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J)
    (x : centralSplitFunctions s hs)
    (e : O ≃ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val))
    (he : ∀ q : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val) →ₐ[ℂ] ℂ,
      centralOrdinaryFramePoint hs *
        WithConv.toConv (q.comp (lemma47SplitCompactComplexRestriction x.val).toAlgHom) =
      WithConv.toConv ((q.comp e.toBialgHom.toAlgHom).comp J.data.outer.parabolicData.compact.coordinate.toAlgHom) *
        centralOrdinaryFramePoint hs)
    (d : Fin r → ℝ)
    (eD : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x.val) →ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))
    (heD : eD.comp (lemma47SplitCompactComplexRestriction x.val) = lemma47SplitCompactComplexRestriction d)
    (k : Fin s) (y : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d) →ₐ[ℂ] ℂ) :
    let q := y.comp (eD.toAlgHom.comp e.toBialgHom.toAlgHom)
    (∀ i : Fin s, q.comp (centralOrdinaryPlaneIsotropicCoordinate s hs
      (centralOrdinaryPairedAxis s hs i) i.isLt).toAlgHom =
        planeOrthogonalDiagonalPoint (centralOrdinarySinglePlaneDiagonal i k)) →
    (∀ l, l ≠ centralOrdinaryPairedAxis s hs k →
      (centralOrdinaryComplexFiberCoefficient s hs l).map q = 1) →
    SinglePlaneRotation label (centralOrdinaryPairedAxis s hs k)
      (y.comp (lemma47SplitCompactComplexRestriction d).toAlgHom) := by
  intro q hq ho
  let a := WithConv.toConv (y.comp (lemma47SplitCompactComplexRestriction d).toAlgHom)
  have hconj : centralOrdinaryFramePoint hs * a =
      WithConv.toConv (q.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom) *
        centralOrdinaryFramePoint hs := by
    have eq : (y.comp eD.toAlgHom).comp (lemma47SplitCompactComplexRestriction x.val).toAlgHom =
        y.comp (lemma47SplitCompactComplexRestriction d).toAlgHom := by
      rw [AlgHom.comp_assoc]
      exact congrArg (fun f ↦ y.comp f) (congrArg BialgHom.toAlgHom heD)
    have hρ : J.data.outer.parabolicData.compact.coordinate =
        centralOriginalOrdinaryComplexRestriction s hs := hJ.2.2.1
    have ht := he (y.comp eD.toAlgHom)
    rw [eq, hρ, AlgHom.comp_assoc y] at ht
    exact ht
  have hblock (l : Fin (r - s)) :
      splitPointBlock label a.ofConv l = (centralOrdinaryComplexFiberCoefficient s hs l).map q :=
    (centralOrdinaryFramePoint_fibreMatrix hs q a hconj l).symm
  refine ⟨⟨centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs k) k.isLt, ?_⟩,
    fun l hl ↦ (hblock l).trans (ho l hl)⟩
  change planeIsotropicChangeInverse *
      (splitPointBlock label a.ofConv (centralOrdinaryPairedAxis s hs k)).submatrix _ _ *
        planeIsotropicChange = _
  rw [hblock]
  exact planePoint_matrix hs k q (hq k)

end Planes
end ClassicalFPP.SectionFour
