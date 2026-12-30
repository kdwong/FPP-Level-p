import AlgebraicFPP.Symplectic.CentralizerRealization
import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.SectionFiveQuaternionicContentParabolicStructure
import ClassicalFPP.SectionFiveQuaternionicWeightCoordinates

/-! The full content Levi in the positive symplectic coordinates. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

def coordinateBasis (p q : ℕ) :
    Basis (Fin p ⊕ Fin q) ℂ (quaternionicFullCartan
      (signaturePlaneSign (Fin p) (Fin q)) (signaturePlaneSign_square _ _)) :=
  (originalQuaternionicCompactCartanBasis p q).map
    (originalQuaternionicCartanEquiv p q).toLinearEquiv

theorem full_weight (i : I) (Y : H) :
    (b) i Y = ((E) Y.val).val (.inl i) (.inl i) :=
  originalQuaternionicFullWeightBasis_eval p q i Y

theorem coordinate_repr (lam : Dual ℂ H) (i : I) :
    (b).repr lam i = lam (coordinateBasis p q i) := by
  change (coordinateBasis p q).dualBasis.repr lam i = _
  rw [Basis.dualBasis_repr]

theorem coordinate_eval (i k : I) :
    (b) i (coordinateBasis p q k) = if i = k then 1 else 0 := by
  change (coordinateBasis p q).dualBasis i (coordinateBasis p q k) = _
  simp [Basis.dualBasis_apply_self,Finsupp.single_apply,eq_comm]

theorem coordinate_diagonal (Y : H) : ((E) Y.val).val.toBlocks₁₁.IsDiag := by
  have hm : (E) Y.val ∈ minusculeCartan («I» := I) := Y.property
  have hd := (minusculeCartan_mem_iff _).mp hm
  intro i k h
  exact hd (show (Sum.inl i : I ⊕ I) ≠ Sum.inl k by simpa using h)

theorem coordinate_unit (k : I) :
    ((E) (coordinateBasis p q k).val).val.toBlocks₁₁ = single k k 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    change ((E) (coordinateBasis p q k).val).val (.inl i) (.inl i) = _
    rw [← full_weight,coordinate_eval]
    simp [single_apply,eq_comm]
  · rw [coordinate_diagonal _ hij]
    by_cases hi : k = i
    · subst k
      simp [single_apply,hij,Ne.symm hij]
    simp [single_apply,hi,Ne.symm hi]

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q

theorem mem_levi (Y : G) :
    Y ∈ (Q).l ↔ ⁅symplecticLevi (Matrix.diagonal (fun i ↦ ((c) i : ℂ))), (E) Y⁆ = 0 := by
  rw [(Q).mem_levi_iff_grading_lie_eq_zero,← quaternionicContentGrading_matrix α β,
    ← LieEquiv.map_lie]
  change ⁅quaternionicContentGrading α β,Y⁆ = 0 ↔ (E) ⁅quaternionicContentGrading α β,Y⁆ = 0
  exact (map_eq_zero_iff (E) (E).injective).symm

def realization : Fibre.Realization (Q).l (c) :=
  Fibre.centralizerRealization (c) (E) (Q).l (quaternionicContentCoordinates_pos hα hβ)
    (mem_levi α β hα hβ i₀)

local notation "D" => realization α β hα hβ i₀

theorem matrix_levi (Y : (Q).l) :
    (D).matrix Y = ((E) Y.val).val.toBlocks₁₁ := rfl

theorem diagonal (Y : (Q).C.h) : ((D).matrix ((j) Y)).IsDiag :=
  coordinate_diagonal (p := p) (q := q) Y

theorem matrix_unit (i : I) : (D).matrix ((j) ((a) i)) = single i i 1 := coordinate_unit i

end ClassicalFPP.SectionFive.Contents
