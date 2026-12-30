import ClassicalFPP.SectionEightPairSums
import ClassicalFPP.RealWeightCoordinates
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! The projection for a positive symmetric form. Only roots on the walls need to be removed. -/
noncomputable section
open Module ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem nearest_of_normal (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (v p q : V)
    (h : B (v - q) (v - q) ≤ B (v - p) (v - p))
    (hn : 0 ≤ B (p - q) (v - p)) : q = p := by
  by_contra hne
  have hpos := hp (p - q) (sub_ne_zero.mpr (Ne.symm hne))
  rw [show v - q = (v - p) + (p - q) by abel] at h
  simp only [map_add,LinearMap.add_apply,hs.eq (v-p) (p-q)] at h
  linarith

variable [Module ℂ V] [IsScalarTower ℝ ℂ V] (e : Basis (Fin n) ℂ V) (S : Sites (Fin n))

theorem ofReal_scalar (x : ℝ) (v : V) : (x : ℂ) • v = x • v := by
  rw [show (x : ℂ) = x • (1 : ℂ) by rw [Complex.real_smul,mul_one],smul_assoc,one_smul]

def sumPolarity (i j : Fin n) : ℝ := Sites.polarity (S.val i + S.val j)

theorem signed_weight (ho : StrictAnti S.val) :
    realCoordinateWeightMap e S.signedContent =
      realCoordinateWeightMap e (fun i ↦ (S.val i : ℝ) / 2) -
        (1/2 : ℝ) • ((∑ p ∈ pairs n, difference e p) +
          (∑ p ∈ pairs n, sumRoot e (sumPolarity S) p)) := by
  have hs (i j : Fin n) : sumPolarity S i j = sumPolarity S j i := by
    unfold sumPolarity
    rw [add_comm]
  apply e.repr.injective
  ext k
  rw [map_sub,Finsupp.sub_apply,← ofReal_scalar,map_smul,Finsupp.smul_apply,
    smul_eq_mul,map_add,Finsupp.add_apply,difference_roots e ho,sumRoot_sum e _ hs,
    realCoordinateWeightMap_coefficients,realCoordinateWeightMap_coefficients,S.signed_root_sum]
  simp only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_add,Finset.sum_add_distrib,sumPolarity]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

omit [IsScalarTower ℝ ℂ V] in
theorem normal_inequality (B : LinearMap.BilinForm ℝ V) (s : Fin n → Fin n → ℝ) (p q : V)
    (hq : ∀ t ∈ pairs n, 0 ≤ B q (sumRoot e s t))
    (hwall : ∀ t ∈ pairs n, S.val t.1 + S.val t.2 = 0 → B p (sumRoot e s t) = 0)
    (haway : ∀ t ∈ pairs n, S.val t.1 + S.val t.2 ≠ 0 → sumPolarity S t.1 t.2 = s t.1 t.2) :
    0 ≤ B (p - q) ((∑ t ∈ pairs n, sumRoot e (sumPolarity S) t) -
      ∑ t ∈ pairs n, sumRoot e s t) := by
  rw [← Finset.sum_sub_distrib,map_sum]
  apply Finset.sum_nonneg
  intro t ht
  by_cases hz : S.val t.1 + S.val t.2 = 0
  · have he : sumRoot e (sumPolarity S) t = 0 := by
      simp [sumRoot,sumPolarity,hz,Sites.polarity]
    rw [he,zero_sub,map_neg,map_sub,LinearMap.sub_apply,hwall t ht hz,zero_sub,neg_neg]
    exact hq t ht
  have he : sumRoot e (sumPolarity S) t = sumRoot e s t := by
    rw [sumRoot,sumRoot,haway t ht hz]
  rw [he,sub_self,map_zero]

end ClassicalFPP.SectionEight
