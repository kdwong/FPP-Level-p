import ClassicalFPP.AugmentationIdealPowers
import ClassicalFPP.CompactAlgebraicCoordinateFunctional
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.SectionFourLemma47CompactKernel
import ClassicalFPP.SectionFourCompactPointSeparation
import Mathlib.RingTheory.LocalProperties.Reduced

noncomputable section

open WithConv Langlands.AlgebraicGeometry Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP

section Derivations

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- Over a field of characteristic zero, derivations preserve the nilradical. -/
private theorem derivation_isNilpotent (D : Derivation ℂ B B) {a : B}
    (ha : IsNilpotent a) : IsNilpotent (D a) := by
  have h (n : ℕ) : ∀ q : ℕ, a ^ n * (D a) ^ q = 0 → IsNilpotent (D a) := by
    induction n with
    | zero =>
      intro q hq
      exact ⟨q, by simpa only [pow_zero, one_mul] using hq⟩
    | succ n ih =>
      intro q hq
      have hD := congrArg (fun x : B ↦ x * D a) (congrArg D hq)
      simp only [D.leibniz, D.leibniz_pow, Nat.succ_sub_one, map_zero, smul_eq_mul,
        nsmul_eq_mul, zero_mul] at hD
      have he : ((n.succ : ℕ) : B) * (a ^ n * (D a) ^ (q + 2)) = 0 := by
        calc
          _ = (a ^ n.succ * ((q : B) * ((D a) ^ (q - 1) * D (D a))) +
                (D a) ^ q * ((n.succ : B) * (a ^ n * D a))) * D a -
                (a ^ n.succ * (D a) ^ q) * ((q : B) * D (D a)) := by
              cases q with
              | zero => simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, sub_zero,
                  pow_zero, one_mul]; ring
              | succ q => simp only [Nat.succ_sub_one, pow_succ]; ring
          _ = 0 := by rw [hD, hq, zero_mul, sub_zero]
      have hu : IsUnit ((n.succ : ℕ) : B) := by
        simpa only [map_natCast] using
          ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.succ_ne_zero) :
            IsUnit ((n.succ : ℕ) : ℂ)).map (algebraMap ℂ B))
      apply ih (q + 2)
      apply hu.mul_left_cancel
      rw [mul_zero, he]
  obtain ⟨n, hn⟩ := ha
  exact h n 0 (by simpa only [pow_zero, mul_one] using hn)

end Derivations

section Hopf

variable (B : Type*) [CommRing B] [HopfAlgebra ℂ B] [Algebra.FiniteType ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

local notation "m₁" => hopfAugmentationIdeal ℂ B

private theorem nilradical_le_augmentation_power (n : ℕ) :
    nilradical B ≤ m₁ ^ n := by
  letI := finiteDimensional_augmentationCotangent (B := B)
  apply invariantDerivationStableIdeal_le_powers
  · intro a ha
    change (Bialgebra.counitAlgHom ℂ B) a = 0
    exact ((mem_nilradical.mp ha).map (Bialgebra.counitAlgHom ℂ B)).eq_zero
  · intro D a ha
    exact mem_nilradical.mpr (derivation_isNilpotent D.val (mem_nilradical.mp ha))

/-- A finite type commutative Hopf algebra over the complex numbers is
reduced. The nilradical lies in every power of the augmentation ideal.
Translations give the same containment at each maximal ideal, and
the local Krull intersection theorem finishes the proof. -/
theorem isReduced_of_complex_hopf_of_finiteType : IsReduced B := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  refine ⟨fun a ha ↦ eq_zero_of_localization a (fun m hm ↦ ?_)⟩
  letI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  letI := isJacobsonRing_of_finiteType (A := ℂ) (B := B)
  letI := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ m)
  let e : (B ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let p := e.comp (Ideal.Quotient.mkₐ ℂ m)
  let g : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  let T := regularTranslation g.ofConv
  let S := regularTranslation (g⁻¹).ofConv
  have hST : ∀ x : B, S (T x) = x := by
    intro x
    let ρ := pointRepresentation (inferInstance : TauCeti.Comodule ℂ B B)
    simp only [S, T, regularTranslation_apply]
    change ρ g⁻¹ (ρ g x) = x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hS : Ideal.map S.toRingHom m₁ ≤ m := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change S x ∈ m
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply e.injective
    rw [map_zero]
    change p (S x) = 0
    rw [show p = g.ofConv from rfl, show S x = atPoint (g⁻¹).ofConv
      (inferInstance : TauCeti.Comodule ℂ B B) x from regularTranslation_apply _ _,
      regular_eval_atPoint, toConv_ofConv, toConv_ofConv, mul_inv_cancel]
    exact hx
  have hmPow (n : ℕ) : a ∈ m ^ n := by
    have hTx := nilradical_le_augmentation_power B n
      (mem_nilradical.mpr (ha.map T))
    have hmem := Ideal.mem_map_of_mem S.toRingHom hTx
    rw [Ideal.map_pow, show S.toRingHom (T a) = a from hST a] at hmem
    exact (pow_le_pow_left' hS n) hmem
  let L := Localization.AtPrime m
  let M := IsLocalRing.maximalIdeal L
  apply Ideal.mem_bot.mp
  rw [← M.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal.isMaximal L).ne_top]
  refine Ideal.mem_iInf.mpr fun n ↦ ?_
  have hmem := Ideal.mem_map_of_mem (algebraMap B L) (hmPow n)
  rwa [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal] at hmem

end Hopf

namespace SectionFour

open LieAlgebra Langlands.RealCoveringGroups

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- Complex points separate the compact coordinate algebra of every
coarsened flag, in particular the two-line, plane-and-line and end walls. -/
theorem lemma47WallCompactAlgebraicPointsSeparate {n : ℕ} (y : Fin n → ℝ) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) := by
  let A := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
  let C := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
  let r := lemma47SplitCompactComplexRestriction y
  letI : Algebra.FiniteType ℂ A := Algebra.FiniteType.of_surjective
    (compactGeneralLinearCoordinateEquiv n).toAlgHom (compactGeneralLinearCoordinateEquiv n).surjective
  letI : Algebra.FiniteType ℂ C := Algebra.FiniteType.of_surjective r.toAlgHom
    (lemma47SplitCompactComplexRestriction_surjective y)
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective (originalSymplecticCartanPair n).inclusion.toLinearMap
      (originalSymplecticCartanPair n).injective_inclusion
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ C) :=
    Module.Finite.of_injective (coordinateTangentMap r).toLinearMap
      (coordinateTangentMap_injective_of_surjective r (lemma47SplitCompactComplexRestriction_surjective y))
  letI : IsReduced C := isReduced_of_complex_hopf_of_finiteType C
  exact algebraicPointsSeparate_of_reduced_finiteType C

end SectionFour
end ClassicalFPP
