import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import ClassicalFPP.SectionFiveMinusculeHalfSum
import ClassicalFPP.PositiveRootSubalgebraSigns
import ClassicalFPP.SectionSixOriginalFullRho
import ClassicalFPP.ProductCompactRho

/-! The compact half-sum in the original quaternionic Cartan coordinates. -/

noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators

namespace ClassicalFPP.SectionFive

/-- The standard positive symplectic half-sum in every rank. -/
theorem minusculeStandardPositiveElement_halfSum (r : ℕ) :
    cartanRootHalfSum (minusculeCartan (I := Fin r))
      (fun α ↦ 0 < (α.val (minusculeStandardPositiveElement r)).re) =
        minusculeRowWeight (fun i : Fin r ↦ ((r - i.val : ℕ) : ℂ)) := by
  classical
  cases r with
  | zero =>
    letI : IsEmpty (minusculeCartan (I := Fin 0)).root := ⟨fun α ↦ by
      have h := minusculeStandardPositiveElement_regular 0 α
      simpa [minusculeStandardPositiveElement] using h⟩
    simp [cartanRootHalfSum, minusculeRowWeight]
  | succ n =>
    obtain ⟨b, s, H, hcoord, hbase, _, hpositive⟩ :=
      exists_minusculePositiveAlgebra n
    have hs := positiveRootSubalgebra_root_signs_of_eq
      (minusculeCartan (I := Fin (n + 1))) H (minusculeStandardPositiveElement (n + 1))
      (hpositive.symm.trans (chosenMinusculeStandardPositiveElement_positiveAlgebra n))
    rw [← minusculeRho_eq_row b s hcoord]
    unfold cartanRootHalfSum minusculeRho
    congr 2
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hbase α).trans (hs α)).symm

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "H" => minusculeCartan (I := Fin p)
local notation "J" => minusculeCartan (I := Fin q)
local notation "C" => originalQuaternionicCompactCartanEquiv p q
local notation "W" => originalQuaternionicCompactWeightEquiv p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

attribute [local irreducible] originalQuaternionicCompactWeightEquiv
  originalQuaternionicCompactCartanEquiv originalQuaternionicCompactRootEquiv

/-- The compact half-sum is the pair of the standard type-C half-sums. -/
theorem originalQuaternionicCompactWeightData_rho :
    (originalQuaternionicCompactWeightData p q).rho =
      W (minusculeRowWeight (fun i : Fin p ↦ ((p - i.val : ℕ) : ℂ)),
        minusculeRowWeight (fun j : Fin q ↦ ((q - j.val : ℕ) : ℂ))) := by
  classical
  refine Eq.trans ?_ (congrArg₂
    (fun (x : Module.Dual ℂ H) (y : Module.Dual ℂ J) ↦ W (x, y))
    (minusculeStandardPositiveElement_halfSum p)
    (minusculeStandardPositiveElement_halfSum q))
  let E := originalQuaternionicCompactRootEquiv p q
  let z₀ := originalQuaternionicStandardPositiveElement p q
  have hz : C z₀ = (minusculeStandardPositiveElement p,
      minusculeStandardPositiveElement q) := (C).apply_symm_apply _
  let f (γ : (T).root) := if 0 < (γ.val z₀).re then γ.val.toLinear else 0
  let a (α : (H).root) :=
    if 0 < (α.val (minusculeStandardPositiveElement p)).re then α.val.toLinear else 0
  let b (β : (J).root) :=
    if 0 < (β.val (minusculeStandardPositiveElement q)).re then β.val.toLinear else 0
  have hf₁ (α : (H).root) : f (E (.inl α)) = W (a α, 0) := by
    have he : (E (.inl α)).val z₀ = α.val (minusculeStandardPositiveElement p) :=
      (originalQuaternionicCompactRoot_inl_apply p q α z₀).trans
        (congrArg (fun z : H × J ↦ α.val z.1) hz)
    by_cases h : 0 < (α.val (minusculeStandardPositiveElement p)).re
    · have hγ : 0 < ((E (.inl α)).val z₀).re := he.symm ▸ h
      exact (show f (E (.inl α)) = (E (.inl α)).val.toLinear from if_pos hγ).trans
        ((originalQuaternionicCompactRootEquiv_inl_toLinear p q α).trans
          (congrArg (fun ν : Module.Dual ℂ H ↦ W (ν, 0)) (if_pos h).symm))
    · have hγ : ¬ 0 < ((E (.inl α)).val z₀).re := he.symm ▸ h
      exact (show f (E (.inl α)) = 0 from if_neg hγ).trans
        ((W).map_zero.symm.trans
          (congrArg (fun ν : Module.Dual ℂ H ↦ W (ν, 0)) (if_neg h).symm))
  have hf₂ (β : (J).root) : f (E (.inr β)) = W (0, b β) := by
    have he : (E (.inr β)).val z₀ = β.val (minusculeStandardPositiveElement q) :=
      (originalQuaternionicCompactRoot_inr_apply p q β z₀).trans
        (congrArg (fun z : H × J ↦ β.val z.2) hz)
    by_cases h : 0 < (β.val (minusculeStandardPositiveElement q)).re
    · have hγ : 0 < ((E (.inr β)).val z₀).re := he.symm ▸ h
      exact (show f (E (.inr β)) = (E (.inr β)).val.toLinear from if_pos hγ).trans
        ((originalQuaternionicCompactRootEquiv_inr_toLinear p q β).trans
          (congrArg (fun ν : Module.Dual ℂ J ↦ W (0, ν)) (if_pos h).symm))
    · have hγ : ¬ 0 < ((E (.inr β)).val z₀).re := he.symm ▸ h
      exact (show f (E (.inr β)) = 0 from if_neg hγ).trans
        ((W).map_zero.symm.trans
          (congrArg (fun ν : Module.Dual ℂ J ↦ W (0, ν)) (if_neg h).symm))
  have hsum := sum_of_sum_equiv E (W).toLinearMap f a b hf₁ hf₂
  change cartanRootHalfSum T (fun γ ↦ 0 < (γ.val z₀).re) = _
  simp only [cartanRootHalfSum, Finset.sum_filter]
  change (1 / 2 : ℂ) • (∑ γ, f γ) =
    W ((1 / 2 : ℂ) • (∑ α, a α), (1 / 2 : ℂ) • (∑ β, b β))
  exact (congrArg (fun ν : Module.Dual ℂ T ↦ (1 / 2 : ℂ) • ν) hsum).trans
    ((W).map_smul (1 / 2 : ℂ) (∑ α, a α, ∑ β, b β)).symm

end ClassicalFPP.SectionFive
