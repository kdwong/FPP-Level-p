import AlgebraicFPP.SphericalIntegral
import AlgebraicFPP.DiagonalTrace

/-! The fixed hyperplane for compact block integrals. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

/-- A traceless diagonal with two equal adjacent entries is a linear
combination of the projected matrix units outside those two positions. -/
theorem diagonal_block_expansion (v : Diagonal n) (a : I) :
    ∑ j, (v.val j - v.val a) • diagonalUnit j = v := by
  have hs : ∑ j : I, diagonalUnit j = 0 := by
    have he : ∑ j, (Pi.single j (1 : ℝ) : I → ℝ) = fun _ ↦ 1 := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    unfold diagonalUnit
    rw [← map_sum,he]
    apply Subtype.ext
    funext i
    change 1 - (∑ _ : I, (1 : ℝ)) / (n+1 : ℝ) = 0
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,Nat.cast_add,Nat.cast_one,div_self (by positivity),sub_self]
  have e (j : I) : (v.val j - v.val a) • diagonalUnit j =
      v.val j • diagonalUnit j - v.val a • diagonalUnit j :=
    by
      apply Subtype.ext
      funext i
      exact sub_mul (v.val j) (v.val a) ((diagonalUnit j).val i)
  simp_rw [e]
  rw [Finset.sum_sub_distrib,diagonal_expansion,← Finset.smul_sum,hs,smul_zero,sub_zero]

namespace SphericalInduction
open RationalComodule SectionTen WithConv
variable (D : SphericalInduction R τ ν d)
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "σ₀" => Equiv.refl (Fin (n+1))

namespace CompactPicture
variable {D : SphericalInduction R τ ν d} (E : D.CompactPicture)

/-- Evaluation on any fixed vector is real-linear in the diagonal. -/
def diagonalEvaluation (w : Fin τ.dim → ℂ) : Diagonal n →ₗ[ℝ] ℂ where
  toFun v := E.diagonal v w
  map_add' u v := by
    have he (x : Diagonal n) :
        E.diagonal x w = R.point 1 (E.embed σ₀ (D.coefficients σ₀ x w)) := by
      rw [E.evaluate,map_one]
      rfl
    rw [he,he,he,D.add,map_add,map_add]
  map_smul' a v := by
    have he (x : Diagonal n) :
        E.diagonal x w = R.point 1 (E.embed σ₀ (D.coefficients σ₀ x w)) := by
      rw [E.evaluate,map_one]
      rfl
    rw [he,he,D.real,map_smul,map_smul]
    rfl

theorem diagonal_block (i : Fin n) (k : R.K)
    (hk : ∀ j, j ≠ i.castSucc → j ≠ i.succ → ∀ w,
      E.diagonal (diagonalUnit j) (R.action τ.action k w) = E.diagonal (diagonalUnit j) w)
    (v : Diagonal n) (hv : v.val i.castSucc = v.val i.succ) (w : Fin τ.dim → ℂ) :
    E.diagonal v (R.action τ.action k w) = E.diagonal v w := by
  change E.diagonalEvaluation (R.action τ.action k w) v = E.diagonalEvaluation w v
  rw [← diagonal_block_expansion v i.castSucc,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul]
  by_cases h : j = i.castSucc
  · rw [h,sub_self,zero_smul,zero_smul]
  by_cases h' : j = i.succ
  · rw [h',hv,sub_self,zero_smul,zero_smul]
  exact congrArg (fun z : ℂ ↦ (v.val j - v.val i.castSucc) • z) (hk j h h' w)

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
