import AlgebraicFPP.UnitaryDefiniteUnits
import AlgebraicFPP.UnitaryAngularRestriction
import AlgebraicFPP.Symplectic.UnitaryInducingOrientations

/-! The two angular characters on a common ordered split Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant

variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-- Changing the orientation of a balanced row preserves all the
induction coordinates and the normalized principal series. -/
def withOrientations (b : Fin d.length → Bool) :
    C.BlockInductionCoordinates (d.orient b) B D :=
  { Q with order := Q.order }

theorem principal_withOrientations (b : Fin d.length → Bool)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    (Q.withOrientations b).IsPrincipalSeries Z := hZ

/-- In split coordinates the offset is the coefficient of the
Hermitian involution on the corresponding block. -/
theorem angular_split (X : g) :
    d.angularTrace 0 (C.lie X) =
      angular d Q.order (fun l ↦ ((d.block l).orientationOffset : ℂ)) (Q.splitCoordinates X) := by
  have he : d.angularTrace 0 (C.lie X) = (angularMatrix d * C.lie X).trace := by
    simp [UnitaryBlockDatum.angularTrace,PolarRestriction.weightedTrace,angularMatrix,
      Matrix.trace,diagonal_mul]
  rw [he,← unitarySplitBasis_trace Q.splitBasis,← ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,
    Q.split_angular_matrix,add_mul]
  change (_ * Q.splitCoordinates X + (_ * d.splitGram Q.order) * Q.splitCoordinates X).trace = _
  rw [mul_assoc]
  simp only [Matrix.trace,diag_apply,Matrix.add_apply,diagonal_mul,angular]

theorem oriented_angular_split (b : Fin d.length → Bool) (X : g) :
    (d.orient b).angularTrace 0 (C.lie X) =
      angular d Q.order (fun l ↦ (((d.orient b).block l).orientationOffset : ℂ))
        (Q.splitCoordinates X) :=
  (Q.withOrientations b).angular_split X

theorem oriented_definite_weight (b : Fin d.length → Bool) {s : ℂ} (hs : s*s = 1)
    (i j : Fin (r)) :
    (d.orient b).angularTrace 0 (C.lie (Q.definiteUnit k s s i j).val) =
      if i = j then (d.leviContent k : ℂ) +
        (((d.orient b).block k).orientationOffset : ℂ) * s else 0 := by
  rw [Q.oriented_angular_split,Q.split_definiteUnit,angular_unit d Q.order k _ hs]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
