import ClassicalFPP.SectionFiveMinusculeCoroots
import ClassicalFPP.SectionFiveLowestWeight
import ClassicalFPP.HighestGradingCoinvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightVector
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition

/-! Prefix inequalities for weights of irreducible compact symplectic representations. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical BigOperators
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The diagonal Cartan element with its first `j` coordinates equal to one
and its remaining coordinates equal to zero. -/
def minusculePrefixElement (r j : ℕ) : minusculeCartan (I := Fin r) :=
  minusculeDiagonal (fun i ↦ if i.val < j then 1 else 0)

private theorem simple_prefix_nonneg {r : ℕ} (i : Fin r) (j : ℕ) :
    0 ≤ (minusculeSimpleWeight i (minusculePrefixElement r j)).re := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [minusculeSimpleWeight, Fin.val_last, Nat.lt_irrefl, if_false,
        LinearMap.smul_apply, minusculePrefixElement, minusculeCartanCoordinate_diagonal,
        smul_eq_mul]
      split_ifs <;> norm_num
    · simp only [minusculeSimpleWeight, Fin.val_castSucc,
        show k.val + 1 < n + 1 by omega, if_true, Fin.orderSucc_castSucc,
        LinearMap.sub_apply, minusculePrefixElement, minusculeCartanCoordinate_diagonal,
        Fin.val_succ]
      split_ifs <;> norm_num at *
      all_goals omega

private theorem root_prefix_nonneg {r : ℕ}
    (b : (IsKilling.rootSystem (minusculeCartan (I := Fin r))).Base)
    (s : b.support ≃ Fin r)
    (hcoord : ∀ i : b.support, (IsKilling.rootSystem _).root i = minusculeSimpleWeight (s i))
    (j : ℕ) (γ : (minusculeCartan (I := Fin r)).root) (hγ : b.IsPos γ) :
    0 ≤ (γ.1 (minusculePrefixElement r j)).re := by
  refine hγ.induction_on_add
    (p := fun γ ↦ 0 ≤ ((IsKilling.rootSystem _).root γ (minusculePrefixElement r j)).re) ?_ ?_
  · intro i hi
    rw [hcoord ⟨i, hi⟩]
    exact simple_prefix_nonneg (s ⟨i, hi⟩) j
  · intro i k l hl hi hk
    rw [hl, LinearMap.add_apply, Complex.add_re]
    exact add_nonneg hi (by rw [hcoord ⟨k, hk⟩]; exact simple_prefix_nonneg _ j)

variable {n : ℕ}
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))

/-- A prefix Cartan element acts diagonally on a symplectic highest-weight
representation, and its eigenvalues are bounded by the highest-weight prefix. -/
theorem minuscule_prefix_spectral_bounds
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [LieModule.IsIrreducible ℂ g V]
    (μ : Weight (n + 1)) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v)
    (j : ℕ) :
    let T := LieModule.toEnd ℂ g V (minusculePrefixElement (n + 1) j).val
    (⨆ c : ℂ, T.eigenspace c) = ⊤ ∧
      ∀ (c : ℂ) (w : V), w ≠ 0 → T w = c • w →
        c.re ≤ ∑ i : Fin (n + 1), if i.val < j then (μ i : ℝ) else 0 := by
  dsimp only
  obtain ⟨b, s, H, hcoord, hbase, hregular, hpositive⟩ := exists_minusculePositiveAlgebra n
  let G := minusculePrefixElement (n + 1) j
  let n₀ := positiveRootSubalgebra h (-H)
  let b₀ := nonnegativeRootSubalgebra h H
  let J := {γ : (h).root // (γ.1 H).re < 0}
  let α : J → ℂ := fun γ ↦ -(γ.val.1 G)
  have hα (γ : J) : 0 ≤ (α γ).re := by
    have hn : ¬ b.IsPos γ.val := fun hp ↦ (γ.property.not_gt ((hbase _).mp hp))
    have hp := (RootPairing.Base.IsPos.or_neg b γ.val).resolve_left hn
    have he := root_prefix_nonneg b s hcoord j _ hp
    change 0 ≤ ((IsKilling.rootSystem h).root
      ((IsKilling.rootSystem h).reflectionPerm γ.val γ.val) G).re at he
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self] at he
    exact he
  have hn : n₀.toSubmodule ≤
      ⨆ γ : J, (LieModule.toEnd ℂ g g G.val).eigenspace (-α γ) := by
    change (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re),
      rootSpace h (a : h → ℂ)).toSubmodule ≤ _
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
    by_cases hz : rootSpace h (a : h → ℂ) = ⊥
    · have hx0 : x = 0 := by
        have hx' : x ∈ rootSpace h (a : h → ℂ) := hx
        rw [hz] at hx'
        exact hx'
      exact hx0 ▸ Submodule.zero_mem _
    have hane : a ≠ 0 := by intro he; simp [he] at ha
    let aw : LieModule.Weight ℂ h g := ⟨a, hz⟩
    let γ : (h).root := ⟨aw, by
      simpa [LieSubalgebra.root] using
        (show aw.IsNonZero from fun he ↦ hane (DFunLike.coe_injective he))⟩
    let γ' : J := ⟨γ, by
      change (a H).re < 0
      simpa only [map_neg, Complex.neg_re, neg_pos] using ha⟩
    apply Submodule.mem_iSup_of_mem γ'
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅G.val, x⁆ = (-α γ') • x
    have he := IsKilling.lie_eq_smul_of_mem_rootSpace hx G
    change ⁅G.val, x⁆ = a G • x at he
    have heq : -α γ' = a G := by
      change -(-(a G)) = a G
      exact neg_neg _
    rw [heq]
    exact he
  have hreg (a : Module.Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hz
    let aw : LieModule.Weight ℂ h g := ⟨a, ha⟩
    exact hregular ⟨aw, by simpa [LieSubalgebra.root] using
      (show aw.IsNonZero from fun he ↦ hz (DFunLike.coe_injective he))⟩ he
  have hb (Y : g) (hY : Y ∈ b₀) : ∃ c : ℂ, ⁅Y, v⁆ = c • v := by
    have he := nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hreg
    have hY' : Y ∈ b₀.toSubmodule := hY
    rw [he] at hY'
    obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hY'
    have hvB := hv.2.2 B ((congrArg (fun S : LieSubalgebra ℂ g ↦ B ∈ S) hpositive).mpr hB)
    have hvA := (LieModule.mem_weightSpace _ _).mp hv.2.1 ⟨A, hA⟩
    change ⁅A, v⁆ = (minusculeRowWeight (fun i ↦ (μ i : ℂ))) ⟨A, hA⟩ • v at hvA
    exact ⟨_, by rw [← hAB, add_lie, hvA, hvB, add_zero]⟩
  have hHv := (LieModule.mem_weightSpace _ _).mp hv.2.1 G
  change ⁅G.val, v⁆ = minusculeRowWeight (fun i ↦ (μ i : ℂ)) G • v at hHv
  refine ⟨eigenspaces_eq_top_of_complementary_eigenvector n₀ b₀
    (negative_sup_nonnegative_rootSubalgebra_eq_top h H) G.val α hn
    (minusculeRowWeight (fun i ↦ (μ i : ℂ)) G) v hv.1 hHv hb, ?_⟩
  intro c w hw hcw
  have hbound := realPart_le_of_nonnegative_lowering_weights n₀ b₀
    (negative_sup_nonnegative_rootSubalgebra_eq_top h H) G.val α hn
    (minusculeRowWeight (fun i ↦ (μ i : ℂ)) G) v hv.1
    hHv hb hα c w hw hcw
  simpa only [G, minusculePrefixElement, minusculeRowWeight_diagonal,
    Complex.re_sum, mul_ite, mul_one, mul_zero, apply_ite Complex.re,
    Complex.natCast_re, Complex.zero_re] using hbound

/-- Every weight of an irreducible symplectic highest-weight representation
has prefix sums bounded above by those of the highest weight. -/
theorem minuscule_weight_prefix_bound
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [LieModule.IsIrreducible ℂ g V]
    (μ : Weight (n + 1)) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v)
    (χ : Module.Dual ℂ h) (w : V) (hw : w ≠ 0)
    (hχ : w ∈ LieModule.weightSpace V (χ : h → ℂ)) (j : ℕ) :
    (χ (minusculePrefixElement (n + 1) j)).re ≤
      ∑ i : Fin (n + 1), if i.val < j then (μ i : ℝ) else 0 :=
  (minuscule_prefix_spectral_bounds μ v hv j).2 _ w hw
    ((LieModule.mem_weightSpace _ _).mp hχ _)

end ClassicalFPP.SectionFive
