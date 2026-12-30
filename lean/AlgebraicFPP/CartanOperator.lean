import AlgebraicFPP.CartanTwistIntertwiner
import AlgebraicFPP.HCAdmissibleSchur

/-! Normalization and uniqueness of Cartan operators on simple Harish-Chandra modules. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra
open ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3500

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation] (X : HC.{u} R.pair)

local notation "V" => inCoordinates (P := P.pairCoordinates) R X

/-- A Cartan intertwiner commutes with the compact action and carries
the Lie action to its twist by the Cartan involution. -/
def IsCartanIntertwiner (T : X.obj.V →ₗ[ℂ] X.obj.V) : Prop :=
  (∀ k v, T (X.obj.compactAction k v) = X.obj.compactAction k (T v)) ∧
  ∀ (Y : g₀) v, T (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) =
    X.obj.lieAction (1 ⊗ₜ[ℝ] P.theta Y) (T v)

/-- Schur's lemma applies to the composite of two Cartan intertwiners
because the square of the Cartan involution is the identity. -/
theorem cartanIntertwiners_comp_scalar (hs : Simple X)
    (S T : X.obj.V →ₗ[ℂ] X.obj.V)
    (hS : IsCartanIntertwiner (P := P) X S) (hT : IsCartanIntertwiner (P := P) X T) :
    ∃ a : ℂ, ∀ v, S (T v) = a • v := by
  have hL (Y : g₀) (v : X.obj.V) :
      S (T (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v)) = X.obj.lieAction (1 ⊗ₜ[ℝ] Y) (S (T v)) := by
    rw [hT.2, hS.2, P.isCartan.1 Y]
  have h : (V).Intertwines (V) (S.comp T) := by
    constructor
    · intro z v
      have he := extend_real_intertwiner (V) (V) (LinearMap.id : g₀ →ₗ[ℝ] g₀)
        (S.comp T) hL z v
      rw [LinearMap.baseChange_id] at he
      exact he
    · symm
      apply (Representations.colinear_iff (V) (V) (S.comp T)).mpr
      intro k v
      change S (T (X.obj.compactAction k v)) = X.obj.compactAction k (S (T v))
      rw [hT.1, hS.1]
  have hX := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  obtain ⟨a, ha⟩ := ABPTV.endomorphism_scalar (P := P) (ρX := R) X hX R.separates (ofMap (S.comp T) h)
  exact ⟨a, fun v ↦ LinearMap.congr_fun ha v⟩

/-- An invertible Cartan intertwiner has a nonzero scalar multiple
which is an involution. -/
theorem normalize_cartanIntertwiner (hs : Simple X)
    (T : X.obj.V →ₗ[ℂ] X.obj.V) (ht : Function.Injective T)
    (hT : IsCartanIntertwiner (P := P) X T) :
    ∃ c : ℂ, c ≠ 0 ∧ IsCartanIntertwiner (P := P) X (c • T) ∧
      Function.Involutive (c • T : X.obj.V →ₗ[ℂ] X.obj.V) := by
  obtain ⟨a, ha⟩ := cartanIntertwiners_comp_scalar (P := P) X hs T T hT hT
  have ha₀ : a ≠ 0 := by
    let : Nontrivial X.obj.V := ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hs).1
    obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
    intro h0
    apply hv
    apply ht
    apply ht
    rw [ha, h0, zero_smul, map_zero, map_zero]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ zero_lt_two
  have hc₀ : c ≠ 0 := fun he ↦ inv_ne_zero ha₀ (hc.symm.trans (by rw [he, sq, zero_mul]))
  refine ⟨c, hc₀, ⟨?_, ?_⟩, ?_⟩
  · intro k v
    simp only [LinearMap.smul_apply, hT.1, map_smul]
  · intro Y v
    simp only [LinearMap.smul_apply, hT.2, map_smul]
  · intro v
    change c • T (c • T v) = v
    rw [map_smul, ha, smul_smul, ← sq, hc, inv_smul_smul₀ ha₀]

/-- Two involutions implementing the same Cartan twist agree up to sign. -/
theorem cartanInvolutions_eq_or_neg (hs : Simple X)
    (S T : X.obj.V →ₗ[ℂ] X.obj.V)
    (hS : IsCartanIntertwiner (P := P) X S) (hsq : Function.Involutive S)
    (hT : IsCartanIntertwiner (P := P) X T) (htq : Function.Involutive T) :
    S = T ∨ S = -T := by
  obtain ⟨a, ha⟩ := cartanIntertwiners_comp_scalar (P := P) X hs S T hS hT
  have he (v : X.obj.V) : S v = a • T v := by
    simpa only [htq v] using ha (T v)
  let : Nontrivial X.obj.V := ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hs).1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
  have hsq' : a ^ 2 = 1 := by
    apply smul_left_injective ℂ hv
    change (a ^ 2) • v = (1 : ℂ) • v
    rw [sq, mul_smul, ← ha v, ← map_smul S a (T v), ← he v, hsq v, one_smul]
  rcases sq_eq_one_iff.mp hsq' with h | h
  · left
    apply LinearMap.ext
    intro w
    rw [he, h, one_smul]
  · right
    apply LinearMap.ext
    intro w
    rw [he, h, neg_smul, one_smul, LinearMap.neg_apply]

/-- The isomorphism formulation of Theorem 2.4 and the involution
formulation of Davis and Mason-Brown, Lemma 2.4, coincide on simple modules. -/
theorem cartanTwist_iff_involution (hs : Simple X) :
    IsIsomorphicToCartanTwist (P := P) R X ↔
      ∃ T : X.obj.V →ₗ[ℂ] X.obj.V, IsCartanIntertwiner (P := P) X T ∧ Function.Involutive T := by
  constructor
  · rintro ⟨T, hk, ht⟩
    have hT : IsCartanIntertwiner (P := P) X T.toLinearMap :=
      ⟨(Representations.colinear_iff (V) (V) T.toLinearMap).mp hk.symm, ht⟩
    obtain ⟨c, _, hc, hi⟩ := normalize_cartanIntertwiner (P := P) X hs T.toLinearMap T.injective hT
    exact ⟨c • T.toLinearMap, hc, hi⟩
  · rintro ⟨T, ht, hi⟩
    exact ⟨LinearEquiv.ofBijective T hi.bijective,
      ((Representations.colinear_iff (V) (V) T).mpr ht.1).symm, ht.2⟩

end ClassicalFPP.ABPTV
