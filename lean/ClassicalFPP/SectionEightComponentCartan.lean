import ClassicalFPP.SectionEightUnitaryRestriction
import ClassicalFPP.SectionEightUnitaryCentres

/-! Projection of the compact Cartan onto the two rows of a positive component. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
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
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "m₁" => (p₀ + q₀)
local notation "Π₁" => Sites.componentSupport S a
local notation "D₀" => diagonalEntries (z₁)
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "j₀" => Sites.componentAxis S a
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "inc" => Q.leviPair.inclusion

namespace StarCoordinates

def componentCartan (H : D.h) : D.h :=
  C.coords.symm (fun i ↦ if |S.unitaryGrade i| = a then C.coords H i else 0)

theorem componentCartan_apply (H : D.h) (i : Fin n) :
    C.coords (C.componentCartan S a H) i =
      if |S.unitaryGrade i| = a then C.coords H i else 0 := by
  rw [componentCartan,C.coords.apply_symm_apply]

include ha in
theorem componentCartan_top (H : D.h) (i : Fin p₀) :
    C.coords (C.componentCartan S a H) ((t₀) i) = C.coords H ((t₀) i) := by
  rw [componentCartan_apply,contentLevelIndex_level S.unitaryGrade a i,abs_of_pos ha,if_pos rfl]

include ha in
theorem componentCartan_bottom (H : D.h) (j : Fin q₀) :
    C.coords (C.componentCartan S a H) ((b₀) j) = C.coords H ((b₀) j) := by
  rw [componentCartan_apply,contentNegativeLevelIndex_level S.unitaryGrade a j,abs_neg,
    abs_of_pos ha,if_pos rfl]

include ha in
theorem componentCartan_entry (H : D.h) (i : Fin m₁) :
    diagonalEntries (C.coords (C.componentCartan S a H)) ((j₀) i) =
    diagonalEntries (C.coords H) ((j₀) i) := by
  obtain ⟨k|k,rfl⟩ := finSumFinEquiv.surjective i
  · rw [S.componentAxis_top]
    exact C.componentCartan_top S a ha H k
  rw [S.componentAxis_bottom]
  exact congrArg Neg.neg (C.componentCartan_bottom S a ha H k)

include ha in
theorem componentCartan_supported (H : D.h) :
    CompactFactor.Supported (Π₁) (C.phi (C.componentCartan S a H).val.val).val := by
  rw [C.diag]
  intro i j hij
  have he : i = j := by
    by_contra hn
    exact hij (diagonal_apply_ne _ hn)
  subst j
  rw [diagonal_apply_eq] at hij
  have h : i ∈ (Π₁) := by
    have hx (k : Fin n) (hk : C.coords (C.componentCartan S a H) k ≠ 0) :
        (S.unitaryGrade k : ℂ) = a ∨ (S.unitaryGrade k : ℂ) = -(a : ℂ) := by
      rw [componentCartan_apply] at hk
      have ht : |S.unitaryGrade k| = a := by
        by_contra hh
        exact hk (if_neg hh)
      rcases (abs_eq ha.le).mp ht with h|h
      · exact Or.inl (congrArg Complex.ofReal h)
      exact Or.inr (by rw [h,Complex.ofReal_neg])
    rcases i with i|i
    · exact hx i hij
    change -(S.unitaryGrade i : ℂ) = a ∨ -(S.unitaryGrade i : ℂ) = -(a : ℂ)
    rw [neg_inj,neg_eq_iff_eq_neg,or_comm]
    exact hx i (fun he ↦ hij (congrArg Neg.neg he |>.trans neg_zero))
  exact ⟨h,h⟩

end StarCoordinates

end ClassicalFPP.SectionEight
