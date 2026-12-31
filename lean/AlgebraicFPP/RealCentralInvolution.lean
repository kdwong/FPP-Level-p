import AlgebraicFPP.GroupLikeCompactUnitary
import AlgebraicFPP.Symplectic.RealQuotientPoint
import AlgebraicFPP.CompactCentralPoint
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.SectionSevenLaurentParity

/-! Reality of a central involution of the complexification of a compact group. -/
noncomputable section
open WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule CompactMultiplicity

theorem SectionSeven.halfTurn_square {I : Type} (i : I) :
    toConv (SectionSeven.halfTurn i) * toConv (SectionSeven.halfTurn i) = 1 := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single α z =>
    have hm : (AddMonoidAlgebra.single α z : DiagonalLaurentCoordinate I) =
        z • diagonalLaurentMonomial α := by simp [AddMonoidAlgebra.smul_single]
    rw [hm,map_smul,map_smul]
    have hg := AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) α
    rw [AlgHom.convMul_apply, AlgHom.convOne_apply, hg.comul_eq_tmul_self,
      Algebra.TensorProduct.lift_tmul, hg.counit_eq_one, SectionSeven.halfTurn_monomial,
      ← mul_zpow]
    simp

namespace ABPTV.CompactRealization
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (K : CompactRealization A)
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv ((B) →ₐ[ℂ] ℂ)
local notation "R" => fun p : G ↦ regularTranslation (WithConv.ofConv p)

include K in
/-- Conjugation fixes each central involution. Translation by the
involution and translation by its conjugate must coincide by positivity. -/
theorem real_central_involution (p : G) (h : p*p = 1) (hc : ∀ k, p*k = k*p) :
    ∃ r : A →ₐ[ℝ] ℝ, p.ofConv = complexPoint A r := by
  let γ := CoordinateConjugation.complexification A
  let q := γ.point p
  have hq : q*q = 1 := by unfold q; rw [← γ.point_mul,h,γ.point_one]
  obtain ⟨Λ,_,_,_,hr,hpos⟩ := exists_biinvariant_positive γ K.complexPoints
    K.regular K.separating (fun k ↦ complexificationConjugation_fixed_realPoint _)
  have hcomp (u v : G) (x : B) : (R) u ((R) v x) = (R) (u*v) x := by
    simp only [regularTranslation_apply,atPoint_convMul]
  have h1 (x : B) : (R) 1 x = x := by rw [regularTranslation_apply,atPoint_convOne]
  have hconj (x : B) : (R) p (γ.equiv x) = γ.equiv ((R) q x) := by
    apply K.algebraicPoints
    intro k
    have he (l : G) (a : B) : l.ofConv (γ.equiv a) = conj ((γ.point l).ofConv a) := by
      rw [γ.point_apply,Complex.conj_conj]
    rw [regularTranslation_apply,regular_eval_atPoint,he,he (toConv k),
      regularTranslation_apply,regular_eval_atPoint,γ.point_mul]
  have ht (x : B) : (R) p x = (R) q x := by
    let w := (R) p x - (R) q x
    have he : (R) p w = - (R) q w := by
      unfold w
      rw [map_sub,map_sub,hcomp,hcomp,hcomp,hcomp,h,hq,hc q, neg_sub]
    have he' : Λ (γ.equiv w * w) = -Λ (γ.equiv ((R) q w) * (R) q w) := by
      rw [← hr p, ← regularTranslation_apply, map_mul,hconj,he]
      exact (congrArg Λ (mul_neg (γ.equiv ((R) q w)) ((R) q w))).trans (map_neg Λ _)
    by_contra hn
    have hw : w ≠ 0 := sub_ne_zero.mpr hn
    have hp := hpos w hw
    rw [he',Complex.neg_re] at hp
    have hw' : (R) q w ≠ 0 := by
      intro hz
      have hh := congrArg ((R) q) hz
      rw [hcomp,hq,h1,map_zero] at hh
      exact hw hh
    exact (not_lt_of_ge (neg_nonpos.mpr (hpos _ hw').le)) hp
  apply realPoint_of_fixed
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  have hx := congrArg (1 : G).ofConv (ht x)
  rw [regularTranslation_apply,regular_eval_atPoint,regularTranslation_apply,
    regular_eval_atPoint] at hx
  simpa only [toConv_ofConv,one_mul] using hx.symm

end ABPTV.CompactRealization
end ClassicalFPP
