import SharedGK.Modules.Basic
import SharedGK.HermitianForms.Hermitian
import AlgebraicFPP.Symplectic.RealQuotientPoint

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open LieAlgebra
namespace ABPTV.ScalarCircle

theorem unit_norm_of_power {n : ℕ} [NeZero n] {t : ℂ}
    (h : star (t ^ n) * t ^ n = 1) : star t * t = 1 := by
  have hpow : Complex.normSq t ^ n = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self,mul_pow]
    rw [star_pow] at h
    exact h
  have ht : Complex.normSq t = 1 :=
    (pow_left_inj₀ (Complex.normSq_nonneg t) zero_le_one (NeZero.ne n)).mp
      (hpow.trans (one_pow n).symm)
  exact (Complex.normSq_eq_conj_mul_self (z := t)).symm.trans
    ((congrArg Complex.ofReal ht).trans Complex.ofReal_one)

variable {A g J C : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (R : P.pairCoordinates.Presentation)
  [Group J] [Group C] (j : C →* J) (q : R.K × ℂˣ →* J)

/-- The real points of the central quotient have representatives
consisting of a real compact point and a scalar of absolute value one. -/
theorem lift_real (hq : Function.Surjective q)
    (hi : Function.Injective (fun k ↦ q (k,1)))
    {n : ℕ} [NeZero n] (det : J →* ℂˣ) (hd : ∀ k t, det (q (k,t)) = t ^ n)
    (hu : ∀ c, star (det (j c) : ℂ) * (det (j c) : ℂ) = 1)
    (σ : J →* J) (hj : ∀ c, σ (j c) = j c)
    (he : ∀ k, σ (q (k,1)) = q (R.pointsEquiv.symm
      ((CoordinateConjugation.complexification A).point (R.pointsEquiv k)),1))
    (hs : ∀ t : ℂˣ, star (t : ℂ) * (t : ℂ) = 1 → σ (q (1,t)) = q (1,t))
    (y : C) : ∃ (k : WithConv (A →ₐ[ℝ] ℝ)) (t : ℂˣ),
      star (t : ℂ) * (t : ℂ) = 1 ∧ j y = q (realInclusion (P := P) R k,t) := by
  obtain ⟨⟨k,t⟩,hk⟩ := hq (j y)
  have ht : star (t : ℂ) * (t : ℂ) = 1 := by
    have h := hu y
    rw [← hk,hd,Units.val_pow_eq_pow_val] at h
    exact unit_norm_of_power h
  have hkt : q (k,1) * q (1,t) = j y := by rw [← map_mul]; simpa using hk
  have hf : σ (q (k,1)) = q (k,1) := by
    have h := congrArg σ hkt
    rw [map_mul,hs t ht,hj,← hkt] at h
    exact mul_right_cancel h
  have hk' : (CoordinateConjugation.complexification A).point (R.pointsEquiv k) =
      R.pointsEquiv k := by
    have e := hi ((he k).symm.trans hf)
    exact R.pointsEquiv.symm.injective (e.trans (R.pointsEquiv.symm_apply_apply k).symm)
  obtain ⟨p,hp⟩ := CompactMultiplicity.realPoint_of_fixed (R.pointsEquiv k) hk'
  have hpk : realInclusion (P := P) R (toConv p) = k := by
    apply R.pointsEquiv.injective
    apply WithConv.ext
    exact (point_realInclusion (P := P) R (toConv p)).trans hp.symm
  exact ⟨toConv p,t,ht,by rw [hpk,hk]⟩

end ABPTV.ScalarCircle
end ClassicalFPP
