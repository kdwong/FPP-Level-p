import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralBalancedBasis

/-! Reflection of any subcollection of the orthogonal planes. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups Representation
open ClassicalFPP.RationalComodule WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 710000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
open SectionSeven VectorIndex


open SectionSeven.Axes
namespace IntegralDatum

variable {R : IntegralDatum} {G : Type} [Group G]
  {γ : G ≃* G} {ρ : Representation ℂ G R.LargeSpace}
  {σ : Representation ℂ G R.SmallSpace}

local notation "b" => fun i : R.Axis ↦ Pi.basisFun ℂ R.LargeAxis (.inl i)
local notation "c₀" => R.euclidean
local notation "e" => Pi.basisFun ℂ R.Axis


private theorem reflection_entry {S : Module.End ℂ R.SmallSpace} {i : Fin R.r}
    {t : Bool} (h : S (R.euclidean (R.plusAxis i)) = R.euclidean (R.plusAxis i))
    (h' : S (R.euclidean (R.minusAxis i)) =
      if t then R.euclidean (R.minusAxis i) else -R.euclidean (R.minusAxis i)) (s : Bool) :
    S ((e) (R.circleIndex i s)) (R.plusAxis i) =
      if t = s then (if t then 1 else 1/2) else 0 := by
  have hp : S ((e) (R.plusAxis i)) =
      R.euclidean (R.plusAxis i) +
        Complex.I • (if t then R.euclidean (R.minusAxis i) else -R.euclidean (R.minusAxis i)) := by
    change S (R.isotropicBasis i) = _
    rw [← euclidean_pos,map_add,map_smul,h,h']
  have hm : S ((e) (R.minusAxis i)) =
      (1/2:ℂ) • (R.euclidean (R.plusAxis i) -
        Complex.I • (if t then R.euclidean (R.minusAxis i) else -R.euclidean (R.minusAxis i))) := by
    rw [← h,← h',←map_smul,←map_sub,euclidean_neg,map_smul,smul_smul]
    norm_num
  have e₀ : R.euclidean (R.plusAxis i) (R.plusAxis i) = 1/2 := by
    simp [euclidean,plusAxis,minusAxis,Pi.basisFun_apply,Pi.single_apply]
  have e₁ : R.euclidean (R.minusAxis i) (R.plusAxis i) = -Complex.I/2 := by
    simp [euclidean,plusAxis,minusAxis,Pi.basisFun_apply,Pi.single_apply]
  cases s <;> simp only [circleIndex,Bool.false_eq_true,if_false,if_true,hp,hm]
  all_goals cases t <;> simp [e₀,e₁] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem BalancedPoints.reflection (B : BalancedPoints R γ ρ σ) (hf : 0 < R.f)
    (t : Fin R.r → Bool) :
    ∃ (k : G) (z : Fin R.r → ℂ), R.PreservesBlocks (ρ k) (σ k) ∧ (∀ i, z i ≠ 0) ∧
      ∀ i s, σ k ((e) (R.circleIndex i s)) (R.plusAxis i) = if t i = s then z i else 0 := by
  let S := Finset.univ.filter fun i : R.Axis ↦
    ∃ j : Fin R.r, i = R.minusAxis j ∧ t j = false
  let a := R.realAxis ⟨0,hf⟩
  have ha : a ∉ S := by simp [a,S,realAxis,minusAxis]
  let T := if Even S.card then S else insert a S
  have ht : Even T.card := by
    dsimp only [T]
    split
    · assumption
    rw [Finset.card_insert_of_notMem ha,Nat.even_add_one]
    assumption
  obtain ⟨k,_,hg,h⟩ := B.even T ht
  refine ⟨k,fun i ↦ if t i then 1 else 1/2,hg,fun i ↦ by dsimp only; split <;> norm_num,fun i s ↦ ?_⟩
  refine reflection_entry (S := σ k) (i := i) (t := t i) ?_ ?_ s
  · rw [h]
    dsimp only [T]
    split <;> simp [halfSign,S,a,plusAxis,minusAxis,realAxis]
  rw [h]
  have he : R.minusAxis i ∈ T ↔ t i = false := by
    dsimp only [T]
    split <;> simp [S,a,minusAxis,realAxis]
  simp only [halfSign,he]
  cases t i <;> simp

#print axioms BalancedPoints.reflection
end IntegralDatum
end ClassicalFPP.SectionSix
