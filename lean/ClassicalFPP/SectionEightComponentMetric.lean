import ClassicalFPP.SectionEightPairing
import ClassicalFPP.SectionEightComponentLabels
import ClassicalFPP.ComponentCost

/-! The roots in a unitary component have a common scale on signed differences. -/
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

def signedRow (x : Fin n → ℝ) : I₀ → ℝ :=
  Sum.elim (fun i ↦ x ((t₀) i)) (fun j ↦ -x ((b₀) j))

include ha in
theorem signedRow_single (i : I₀) :
    ∃ x, S.signedRow a x i = 1 ∧ ∀ j, i ≠ j → S.signedRow a x j = 0 := by
  let c : I₀ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  refine ⟨Pi.single ((idx) i) (c i),?_,?_⟩
  · cases i <;> simp [signedRow,componentIndex,c]
  intro j hij
  have h : (Pi.single ((idx) i) (c i) : Fin n → ℝ) ((idx) j) = 0 := by
    rw [Pi.single_eq_of_ne ((S.componentIndex_injective a ha).ne hij.symm)]
  cases j with
  | inl j => exact h
  | inr j => exact (congrArg Neg.neg h).trans neg_zero

end Sites

namespace StarCoordinates

def signedBasis : I₀ → Module.Dual ℂ D.h :=
  Sum.elim (fun i ↦ C.basis ((t₀) i)) (fun j ↦ -C.basis ((b₀) j))

variable [Nontrivial (Fin n)]

include V ha in
theorem signed_difference (i j : I₀) (hij : i ≠ j) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ,
      D.weightForm ((φ₀) x) (C.signedBasis S a i - C.signedBasis S a j) =
        c * (S.signedRow a x i - S.signedRow a x j) := by
  have h := (S.componentIndex_injective a ha).ne hij
  rcases i with i|i <;> rcases j with j|j
  · exact C.difference_formula V h
  · obtain ⟨c,hc,hf⟩ := C.sum_formula V h
    refine ⟨c,hc,fun x ↦ ?_⟩
    simp only [signedBasis,Sites.signedRow,Sum.elim_inl,Sum.elim_inr,sub_neg_eq_add]
    exact hf x
  · obtain ⟨c,hc,hf⟩ := C.sum_formula V h
    refine ⟨c,hc,fun x ↦ ?_⟩
    simp only [signedBasis,Sites.signedRow,Sum.elim_inl,Sum.elim_inr,
      sub_eq_add_neg,← neg_add,map_neg,mul_neg]
    exact congrArg Neg.neg (hf x)
  obtain ⟨c,hc,hf⟩ := C.difference_formula V h.symm
  refine ⟨c,hc,fun x ↦ ?_⟩
  simp only [signedBasis,Sites.signedRow,Sum.elim_inr,neg_sub_neg]
  exact hf x

end StarCoordinates

end ClassicalFPP.SectionEight
