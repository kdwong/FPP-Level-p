import ClassicalFPP.SectionEightComponentMetric
import ClassicalFPP.SectionEightComponentDual
import ClassicalFPP.UnitaryRowCost
import ClassicalFPP.SectionSixOriginalCoordinateMetric

/-! Insertion of the two unitary rows into the compact weight space. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a

local notation "I₀" => Fin p₀ ⊕ Fin q₀
local notation "idx" => Sites.componentIndex S a
local notation "φ₀" => realCoordinateWeightMap (StarCoordinates.basis C)

namespace Sites

def rowVector : I₀ → Fin n → ℝ :=
  Sum.elim (fun i ↦ Pi.single ((t₀) i) 1) (fun j ↦ -Pi.single ((b₀) j) 1)

def rowFunctional (i : I₀) : Module.Dual ℝ (Fin n → ℝ) where
  toFun x := S.signedRow a x i
  map_add' x y := by cases i <;> simp [signedRow,neg_add,add_comm]
  map_smul' c x := by cases i <;> simp [signedRow]

include ha in
theorem rowVector_entry (i j : I₀) :
    S.rowFunctional a i (S.rowVector a j) = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    cases i <;> simp [rowFunctional,signedRow,rowVector]
  have he := (S.componentIndex_injective a ha).ne (Ne.symm h)
  rw [if_neg h]
  cases i <;> cases j <;>
    simp only [componentIndex,Sum.elim_inl,Sum.elim_inr] at he <;>
    simp [rowFunctional,signedRow,rowVector,Pi.single_apply,he]

def insertRow (d : I₀ → ℝ) : Fin n → ℝ := ∑ i, d i • S.rowVector a i

include ha in
theorem signed_add_row (x : Fin n → ℝ) (d : I₀ → ℝ) (i : I₀) :
    S.signedRow a (x + S.insertRow a d) i = S.signedRow a x i + d i := by
  change S.rowFunctional a i (x + S.insertRow a d) = S.rowFunctional a i x + d i
  simp only [insertRow,map_add,map_sum,map_smul,S.rowVector_entry a ha,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end Sites

namespace StarCoordinates

theorem insertRow_dual (d : I₀ → ℝ) :
    (φ₀) (S.insertRow a d) = ∑ i, d i • C.signedBasis S a i := by
  have h (i : I₀) : (φ₀) (S.rowVector a i) = C.signedBasis S a i := by
    cases i <;> simp only [Sites.rowVector,signedBasis,Sum.elim_inl,Sum.elim_inr,
      map_neg,realCoordinateWeightMap_single]
  simp only [Sites.insertRow,map_sum,map_smul,h]

theorem component_dual_entries (v : UnitaryWeight p₀ q₀) :
    C.componentDual S a v = ∑ i, v.entries i • C.signedBasis S a i := by
  have he (x : ℝ) (b : Module.Dual ℂ D.h) : (x : ℂ) • b = x • b :=
    IsScalarTower.algebraMap_smul ℂ x b
  rw [Fintype.sum_sum_type]
  simp only [componentDual,signedBasis,UnitaryWeight.entries,Sum.elim_inl,Sum.elim_inr,
    smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg,he]

theorem insertRow_difference (v w : UnitaryWeight p₀ q₀) :
    (φ₀) (S.insertRow a (fun i ↦ w.shiftedEntries i - v.shiftedEntries i)) =
      C.componentDual S a w - C.componentDual S a v := by
  rw [C.insertRow_dual,C.component_dual_entries,C.component_dual_entries]
  simp only [UnitaryWeight.shifted_sub,sub_smul,Finset.sum_sub_distrib]

end StarCoordinates

end ClassicalFPP.SectionEight
