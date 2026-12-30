import AlgebraicFPP.Symplectic.OrderedDifferential
import AlgebraicFPP.Symplectic.MatrixVermaScalar

/-! On the composite evaluation the center acts by the shifted
Cartan projection at the signed block coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable (r : d.LowerOrder)
local notation "M" => UnitaryMatrixLie p q
local notation "I" => Fin (p + q)
local notation "Zₘ" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (M))
local notation "Λ" => fun i ↦ (d.splitCoordinate (r.slot i) : ℂ)
local notation "χ" => matrixShiftedCartanCharacter (p + q) (lowerCartanProjection (p + q)) (Λ)


open TauCeti.UniversalEnvelopingAlgebra

theorem evaluation_center {V : Representations.{0} Q.ambientPair} (E : Q.Evaluation V)
    (z : Zₘ) (v : V.V) :
    E.map (UniversalEnvelopingAlgebra.lift ℂ
      (V.action.comp (Q.orderedLie r).symm.toLieHom) z.val v) = (χ) z • E.map v := by
  let η : I → ℂ := fun i ↦ (Λ) i - matrixStandardRho (p + q) i
  let a := V.action.comp (Q.orderedLie r).symm.toLieHom
  have hl (x : matrixLowerStrictLie (p + q)) (w : V.V) :
      E.map (a x.val w) = 0 := by
    refine (Q.evaluate_lower r E x.val (fun i j hij ↦ x.property i j hij.le) w).trans ?_
    rw [Finset.sum_eq_zero (fun i _ ↦ mul_eq_zero_of_right _ (x.property i i le_rfl)),
      zero_smul]
  have ht (x : matrixDiagonalLie (p + q)) (w : V.V) :
      E.map (a x.val w) = matrixCartanLieCharacter (p + q) η x • E.map w :=
    Q.evaluate_lower r E x.val (fun _ _ hij ↦ x.property hij.ne) w
  exact enveloping_evaluation_of_positive_congruence
    (matrixDiagonalLie (p + q)) (matrixLowerStrictLie (p + q)) a E.map
    (matrixCartanLieCharacter (p + q) η) hl ht z.val (lowerCartanProjection (p + q) z)
    (lowerCartanProjection_spec (p + q) z) v

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
