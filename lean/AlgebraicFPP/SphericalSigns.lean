import ClassicalFPP.SectionNineReciprocity
import ClassicalFPP.PairFormScaling

/-! Opposite signs are independent of the normalization of the form. -/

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

open SectionFour
variable {Γ : PairConjugation P} {J : HC.{0} R.pair} {U : CompactType A}

/-- Lemma 9.1 on the original invariant form, for any nonzero real
normalization of the comparison. -/
theorem SphericalComparison.signs_of_scale (M : SphericalComparison R Γ J U τ ν d)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    {r : ℝ} (h : M.form = pairFormRealScale H r)
    (hw : ∀ j, ν (Fin.rev j) = -ν j) (hν : Antitone ν)
    (i : Fin n) (hi : d < ν i.castSucc - ν i.succ) :
    ∃ u : U.isotypic (inCoordinates R J).coaction, ∃ v : τ.isotypic (inCoordinates R J).coaction,
      (H.toForm u u).re * (H.toForm v v).re < 0 := by
  obtain ⟨u,v,hneg⟩ := M.signs M.dimension_pos hw hν i hi
  refine ⟨u,v,?_⟩
  rw [h,pairFormRealScale_apply,pairFormRealScale_apply] at hneg
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hneg
  by_contra! hnonneg
  rw [mul_mul_mul_comm] at hneg
  exact (not_lt_of_ge (mul_nonneg (mul_self_nonneg r) hnonneg)) hneg

end SectionNine
end ClassicalFPP
