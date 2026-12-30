import AlgebraicFPP.Symplectic.SplitNestedGrades

/-! Successive restrictions preserve the increasing order of the retained axes. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (G : ℝ → ℝ) (gm : Monotone G) (go : ∀ x, G (-x) = -G x)
local notation "d" => F ∘ signedContent μ
local notation "c" => (G ∘ F) ∘ signedContent μ
local notation "cm" => gm.comp hm
local notation "co" => compose_odd F ho G go
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ν" => retainedRow μ (G ∘ F)
local notation "hν" => retainedRow_antitone μ (G ∘ F) hμ
local notation "u" => F ∘ signedContent (ν)
local notation "a₀" => contentLevelIndex c 0
local notation "e" => zeroFirstProductAxes c
local notation "c₁" => c ∘ (e).symm ∘ Sum.inr
local notation "Pₑ" => originalGradedLeviPair k (c₁)
local notation "Lₑ" => originalGradedLevi k (c₁)
local notation "E" => zeroFactorProductLieEquiv c
local notation "m" => (contentLevelIndexSet d 0).card
local notation "s" => (contentLevelIndexSet u 0).card
local notation "b₀" => contentLevelIndex d 0
local notation "b₁" => contentLevelIndex u 0

include hμ hm ho gm go in
theorem twice_card : m = s := by
  have h₀ : G 0 = 0 := by
    have hh := go 0
    rw [neg_zero] at hh
    linarith
  have he : ((contentLevelIndexSet c 0).filter fun i ↦ d i = 0) = contentLevelIndexSet d 0 := by
    ext i
    simp only [contentLevelIndexSet, Finset.mem_filter, Finset.mem_univ,true_and]
    change G (d i) = 0 ∧ d i = 0 ↔ d i = 0
    exact ⟨And.right,fun h ↦ ⟨by rw [h,h₀],h⟩⟩
  have hh := congrArg (fun t ↦ (Finset.filter (fun i ↦ d i = 0) t).card)
    (Finset.map_orderEmbOfFin_univ (contentLevelIndexSet c 0) rfl)
  rw [Finset.filter_map,Finset.card_map,he] at hh
  rw [← hh]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,contentLevelIndexSet]
  change d ((a₀) i) = 0 ↔ u i = 0
  rw [inner_grading μ hμ F hm ho G gm go]

include hμ hm ho gm go in
theorem twice_axes (h : m = s) (i : Fin m) :
    (a₀) ((b₁) (Fin.cast h i)) = (b₀) i := by
  let f : Fin m → Fin n := fun i ↦ (a₀) ((b₁) (Fin.cast h i))
  have hf : StrictMono f :=
    (a₀).strictMono.comp ((b₁).strictMono.comp (Fin.cast_strictMono h))
  have hmem (j : Fin m) : f j ∈ contentLevelIndexSet d 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact (inner_grading μ hμ F hm ho G gm go _).trans (contentLevelIndex_level u 0 _)
  exact congrFun (Finset.orderEmbOfFin_unique rfl hmem hf) i

include hμ hm ho gm go in
/-- Successive determinant shifts give the same central compact row,
including when one of the relevant ranks is zero. -/
theorem twice_row (h : m = s) (i : Fin m) :
    retainedRow (ν) F (Fin.cast h i) = retainedRow μ F i := by
  have hh := retainedRow_site (ν) F (hν) hm (Fin.cast h i)
  rw [retainedRow_site μ (G ∘ F) hμ (cm),twice_axes μ hμ F hm ho G gm go h,
    ← retainedRow_site μ F hμ hm] at hh
  unfold site at hh
  rw [Fin.val_cast] at hh
  omega

end Retained

end ClassicalFPP.SectionFour
