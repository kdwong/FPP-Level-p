import AlgebraicFPP.Symplectic.CompactRowTrace
import AlgebraicFPP.Symplectic.RowTraceWeights
import ClassicalFPP.SectionFiveQuaternionicCompactPositive
import ClassicalFPP.SectionFiveQuaternionicWeightCoordinates

/-! Evaluation on both compact factors of the quaternionic symplectic group. -/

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
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

open SymplecticSum
variable (α : Weight p) (β : Weight q)
local notation "c" => quaternionicContentCoordinates α β
local notation "X" => originalQuaternionicCompactContentParameter p q α β
local notation "f" => originalQuaternionicCompactCartanEquiv p q
local notation "L" => (fun i : Fin p ↦ (c) (.inl i))
local notation "R" => (fun j : Fin q ↦ (c) (.inr j))

theorem compact_sum (Y : T) :
    (∑ γ : (T).root, if 0 < (γ.val (X)).re then γ.val Y else 0) =
      compactRow (L) ((f) Y).1 + compactRow (R) ((f) Y).2 := by
  let F := fun γ : (T).root ↦ if 0 < (γ.val (X)).re then γ.val Y else 0
  rw [← Equiv.sum_comp (originalQuaternionicCompactRootEquiv p q) F,Fintype.sum_sum_type]
  simp only [F,originalQuaternionicCompactRoot_inl_apply,
    originalQuaternionicCompactRoot_inr_apply,originalQuaternionicCompactContentParameter_factors,
    compactRow]

theorem compact_trace (hα : Antitone α) (hβ : Antitone β) (i : I) :
    (∑ γ : (T).root, if 0 < (γ.val (X)).re then γ.val ((a₀) i) else 0) =
      rowTrace (c) i := by
  have hp := quaternionicContentCoordinates_pos hα hβ
  rw [compact_sum]
  have hl := congrArg Prod.fst (originalQuaternionicCompactCartanBasis_coordinates p q i)
  have hr := congrArg Prod.snd (originalQuaternionicCompactCartanBasis_coordinates p q i)
  cases i with
  | inl i =>
    let y := (f) ((a₀) (.inl i))
    rw [compactRow_single (L) (fun j ↦ hp (.inl j)) y.1 i hl,
      compactRow_zero (R) y.2 hr,add_zero]
    rfl
  | inr i =>
    let y := (f) ((a₀) (.inr i))
    rw [compactRow_zero (L) y.1 hl,
      compactRow_single (R) (fun j ↦ hp (.inr j)) y.2 i hr,zero_add]
    rfl

end ClassicalFPP.SectionFive.Contents
