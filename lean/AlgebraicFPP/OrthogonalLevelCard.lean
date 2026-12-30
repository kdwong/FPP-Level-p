import AlgebraicFPP.OrthogonalCutSummands

/-! A proper grading of an orthogonal algebra requires at least
three defining coordinates. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g


private theorem fixed_or_opposite (ht : Fintype.card J ≤ 2)
    (i j : J) (hij : i ≠ j) (w : J) : w = i ∨ w = j := by
  by_contra! h
  have hc : ({w,i,j} : Finset J).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h.1,h.2]),
      Finset.card_insert_of_notMem (by simp [hij]),Finset.card_singleton]
  exact (by decide : ¬ 3 ≤ 2) (hc.symm.trans_le ((Finset.card_le_univ ({w,i,j} : Finset J)).trans ht))

private theorem fixed_zero {d : J → ℂ} (ho : ∀ i, d (o i) = -d i)
    (i : J) (hi : o i = i) : d i = 0 := by
  have he := ho i
  rw [hi] at he
  have hz : (2 : ℂ) * d i = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem proper_card (Q : ProperThetaStableParabolic P F)
    (φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
    (ho : Function.Involutive o) (d : J → ℂ) (hodd : ∀ i, d (o i) = -d i)
    (hd : (φ Q.grading.val).val = Matrix.diagonal d) : 2 < Fintype.card J := by
  by_contra! ht
  apply Q.proper
  apply top_unique
  intro X _
  apply Q.levi_le_parabolic
  rw [OrthogonalCut.mem_levi,centralizer_coordinates φ Q.grading.val d hd,commute_diagonal_iff]
  intro i j hn
  by_cases hij : i = j
  · rw [hij]
  have hne : i ≠ o j := by
    rintro rfl
    have ha := (mem_orthogonalPairingLieAlgebra_iff o ho _).mp (φ X).property (o j) j
    rw [ho j] at ha
    have hz : (2 : ℂ) * (φ X).val (o j) j = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp ha
    exact hn ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hj := (fixed_or_opposite ht i j hij (o j)).resolve_left hne.symm
  have hi := (fixed_or_opposite ht i j hij (o i)).resolve_right
    (fun he ↦ hne ((ho i).symm.trans (congrArg o he)))
  exact (fixed_zero hodd i hi).trans (fixed_zero hodd j hj).symm

end ClassicalFPP.CompactFactor
