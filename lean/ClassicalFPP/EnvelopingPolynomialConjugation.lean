import SharedGK.Modules.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-! Polynomial inner conjugations on the enveloping centre. -/

noncomputable section

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem polynomial_eq_zero_of_commutator_derivative
    {R : Type*} [Ring R] [Algebra ℂ R] (a : R) (p : Polynomial R)
    (h0 : p.coeff 0 = 0) (hder : p.derivative = C a * p - p * C a) : p = 0 := by
  apply Polynomial.ext
  intro n
  rw [coeff_zero]
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h := congrArg (fun q : Polynomial R ↦ q.coeff n) hder
    rw [coeff_derivative, coeff_sub, coeff_C_mul, coeff_mul_C, ih, mul_zero, zero_mul, sub_self,
      ← Nat.cast_succ, ← nsmul_eq_mul'] at h
    have h' : (n.succ : ℂ) • p.coeff n.succ = 0 := by
      simpa only [Nat.cast_smul_eq_nsmul] using h
    exact (smul_eq_zero.mp h').resolve_left (by exact_mod_cast n.succ_ne_zero)

/-- A polynomial deformation of the enveloping action whose derivative
on Lie generators is commutation by a fixed element fixes the centre.
The coefficient at zero is the original action. -/
theorem enveloping_polynomialConjugation_center
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (Φ : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Polynomial (UniversalEnvelopingAlgebra ℂ g))
    (Y : UniversalEnvelopingAlgebra ℂ g) (hY : Φ Y = C Y)
    (hzero : ∀ u, (Φ u).coeff 0 = u)
    (hι : ∀ X : g, (Φ (UniversalEnvelopingAlgebra.ι ℂ X)).derivative =
      C Y * Φ (UniversalEnvelopingAlgebra.ι ℂ X) - Φ (UniversalEnvelopingAlgebra.ι ℂ X) * C Y)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    Φ z.val = C z.val := by
  let U := UniversalEnvelopingAlgebra ℂ g
  have hder (u : U) : (Φ u).derivative = C Y * Φ u - Φ u * C Y := by
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» X => exact hι X
    | algebraMap c =>
      have hconst : (algebraMap ℂ (Polynomial U) c).derivative = 0 := by
        rw [Polynomial.algebraMap_apply, derivative_C]
      rw [AlgHom.commutes, hconst, Algebra.commutes, sub_self]
    | add u v hu hv =>
      rw [map_add, derivative_add, hu, hv]
      noncomm_ring
    | mul u v hu hv =>
      rw [map_mul, derivative_mul, hu, hv]
      noncomm_ring
  have hcomm : C Y * Φ z.val = Φ z.val * C Y := by
    rw [← hY, ← map_mul, ← map_mul]
    exact congrArg Φ (Subalgebra.mem_center_iff.mp z.property Y)
  have hz : (Φ z.val).derivative = 0 := by rw [hder, hcomm, sub_self]
  apply Polynomial.ext
  intro n
  cases n with
  | zero => rw [coeff_C_zero, hzero]
  | succ n =>
    have hn := congrArg (fun p : Polynomial U ↦ p.coeff n) hz
    rw [coeff_derivative, coeff_zero, ← Nat.cast_succ, ← nsmul_eq_mul'] at hn
    have hn' : (n.succ : ℂ) • (Φ z.val).coeff n.succ = 0 := by
      simpa only [Nat.cast_smul_eq_nsmul] using hn
    rw [coeff_C_of_ne_zero n.succ_ne_zero]
    exact (smul_eq_zero.mp hn').resolve_left (by exact_mod_cast n.succ_ne_zero)

/-- The finite adjoint exponential of an element whose adjoint cube
vanishes fixes the enveloping centre. This applies to the upper and
lower symplectic shears. -/
theorem enveloping_adjointCube_conjugation_center
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] (Y : g)
    (h3 : ∀ X : g, ⁅Y, ⁅Y, ⁅Y, X⁆⁆⁆ = 0)
    (f : g ≃ₗ⁅ℂ⁆ g)
    (hf : ∀ X : g, f X = X + ⁅Y, X⁆ + (1 / 2 : ℂ) • ⁅Y, ⁅Y, X⁆⁆)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ f.toLieHom z.val = z.val := by
  let U := UniversalEnvelopingAlgebra ℂ g
  let ι := UniversalEnvelopingAlgebra.ι ℂ (L := g)
  let y := C (ι Y)
  let D := LieAlgebra.ad ℂ g Y
  let m (n : ℕ) : g →ₗ[ℂ] Polynomial U :=
    { toFun := fun X ↦ monomial n (ι X)
      map_add' := by intro X X'; rw [map_add, map_add]
      map_smul' := by intro c X; rw [map_smul, smul_monomial, RingHom.id_apply] }
  let L := m 0 + (m 1).comp D + (1 / 2 : ℂ) • (m 2).comp (D.comp D)
  have hL (X : g) : L X = C (ι X) + monomial 1 (ι (D X)) +
      (1 / 2 : ℂ) • monomial 2 (ι (D (D X))) := by
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      m, LinearMap.coe_mk, AddHom.coe_mk, monomial_zero_left]
  have hE (n : ℕ) (X : g) :
      y * monomial n (ι X) - monomial n (ι X) * y = monomial n (ι (D X)) := by
    change C (ι Y) * monomial n (ι X) - monomial n (ι X) * C (ι Y) = monomial n (ι ⁅Y, X⁆)
    rw [C_mul_monomial, monomial_mul_C, ← map_sub, LieHom.map_lie, Ring.lie_def]
  have hdouble (a : U) : (1 / 2 : ℂ) • (a * (↑(2 : ℕ) : U)) = a := by
    rw [Nat.cast_two]
    rw [mul_two, ← two_smul ℂ, smul_smul]
    norm_num
  have hd (X : g) : (L X).derivative = y * L X - L X * y := by
    let p := C (ι X)
    let q := monomial 1 (ι (D X))
    let r := monomial 2 (ι (D (D X)))
    have he : y * p - p * y = C (ι (D X)) := by
      simpa only [p, monomial_zero_left] using hE 0 X
    have hq : y * q - q * y = monomial 1 (ι (D (D X))) := hE 1 (D X)
    have hr : y * r - r * y = 0 := by
      have hz : D (D (D X)) = 0 := h3 X
      simpa only [r, hz, map_zero] using hE 2 (D (D X))
    have hsum : y * (p + q + (1 / 2 : ℂ) • r) - (p + q + (1 / 2 : ℂ) • r) * y =
        C (ι (D X)) + monomial 1 (ι (D (D X))) := by
      calc
        _ = (y * p - p * y) + (y * q - q * y) + (1 / 2 : ℂ) • (y * r - r * y) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
          abel
        _ = _ := by rw [he, hq, hr, smul_zero, add_zero]
    rw [hL, hsum, derivative_add, derivative_add, derivative_C, derivative_smul,
      derivative_monomial, derivative_monomial]
    simp only [Nat.reduceSub, Nat.cast_one, mul_one, zero_add, smul_monomial, hdouble,
      monomial_zero_left]
  have h0 (X : g) : (L X).coeff 0 = ι X := by
    rw [hL]
    simp
  let ℒ : g →ₗ⁅ℂ⁆ Polynomial U :=
    { toLinearMap := L
      map_lie' := by
        intro X Z
        apply sub_eq_zero.mp
        change L ⁅X, Z⁆ - ⁅L X, L Z⁆ = 0
        apply polynomial_eq_zero_of_commutator_derivative (ι Y)
        · simp only [Ring.lie_def, coeff_sub, Polynomial.coeff_mul,
            Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0, LieHom.map_lie, sub_self]
        · change (L ⁅X, Z⁆ - ⁅L X, L Z⁆).derivative =
              y * (L ⁅X, Z⁆ - ⁅L X, L Z⁆) - (L ⁅X, Z⁆ - ⁅L X, L Z⁆) * y
          simp only [Ring.lie_def, derivative_sub, derivative_mul, hd]
          noncomm_ring }
  let Φ := UniversalEnvelopingAlgebra.lift ℂ ℒ
  let ev0 := Polynomial.eval₂AlgHom (AlgHom.id ℂ U) 0 (fun a ↦ Commute.zero_right a)
  let ev1 := Polynomial.eval₂AlgHom (AlgHom.id ℂ U) 1 (fun a ↦ Commute.one_right a)
  have hev0 (p : Polynomial U) : ev0 p = p.coeff 0 := by
    change p.eval₂ (RingHom.id U) 0 = p.coeff 0
    rw [Polynomial.eval₂_at_zero, RingHom.id_apply]
  have hev1C (a : U) : ev1 (C a) = a :=
    Polynomial.eval₂_C (RingHom.id U) 1
  have hev1M (n : ℕ) (a : U) : ev1 (monomial n a) = a := by
    change (monomial n a).eval₂ (RingHom.id U) 1 = a
    rw [Polynomial.eval₂_monomial, RingHom.id_apply, one_pow, mul_one]
  have hΦ₀ : ev0.comp Φ = AlgHom.id ℂ U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change ev0 (Φ (ι X)) = ι X
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change ev0 (L X) = ι X
    rw [hev0, h0]
  have hΦ₁ : ev1.comp Φ = TauCeti.UniversalEnvelopingAlgebra.map ℂ f.toLieHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change ev1 (Φ (ι X)) = TauCeti.UniversalEnvelopingAlgebra.map ℂ f.toLieHom (ι X)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
    change ev1 (L X) = ι (f X)
    rw [hL, hf, map_add, map_add, map_smul, map_add, map_add, map_smul]
    rw [hev1C, hev1M, hev1M]
    rfl
  have hY : Φ (ι Y) = C (ι Y) := by
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change L Y = _
    rw [hL]
    simp [D]
  have hin (X : g) : (Φ (ι X)).derivative = C (ι Y) * Φ (ι X) - Φ (ι X) * C (ι Y) := by
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hd X
  have hΦz := enveloping_polynomialConjugation_center Φ (ι Y) hY
    (fun u ↦ by
      have h := DFunLike.congr_fun hΦ₀ u
      change ev0 (Φ u) = u at h
      rwa [hev0] at h) hin z
  have he := congrArg ev1 hΦz
  rw [← DFunLike.congr_fun hΦ₁ z.val]
  simpa only [AlgHom.comp_apply, hev1C] using he

private theorem squareZero_adjoint_twice {R : Type*} [Ring R] (b x : R)
    (hb : b * b = 0) : ⁅b, ⁅b, x⁆⁆ = -(b * x * b + b * x * b) := by
  have hright : x * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
  simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, hb, zero_mul, hright]
  abel

private theorem squareZero_conjugation_eq_adjoint {R : Type*} [Ring R] [Algebra ℂ R]
    (b x : R) (hb : b * b = 0) :
    (1 + b) * x * (1 - b) = x + ⁅b, x⁆ + (1 / 2 : ℂ) • ⁅b, ⁅b, x⁆⁆ := by
  rw [squareZero_adjoint_twice b x hb, smul_neg, ← two_smul ℂ (b * x * b), smul_smul]
  norm_num
  simp only [Ring.lie_def, add_mul, mul_sub, one_mul, mul_one]
  abel

/-- Conjugation by $1+Y$ fixes the enveloping centre if $Y$
has square zero in a faithful associative realization of the Lie algebra. -/
theorem enveloping_squareZero_conjugation_center
    {g R : Type*} [LieRing g] [LieAlgebra ℂ g] [Ring R] [Algebra ℂ R]
    (e : g →ₗ⁅ℂ⁆ R) (he : Function.Injective e) (Y : g) (hY : e Y * e Y = 0)
    (f : g ≃ₗ⁅ℂ⁆ g) (hf : ∀ X, e (f X) = (1 + e Y) * e X * (1 - e Y))
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ f.toLieHom z.val = z.val := by
  let b := e Y
  have hsq : b * b = 0 := hY
  have hright (x : R) : x * b * b = 0 := by rw [mul_assoc, hsq, mul_zero]
  refine enveloping_adjointCube_conjugation_center Y (fun X ↦ he ?_) f
    (fun X ↦ he ?_) z
  · rw [map_zero, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie]
    change ⁅b, ⁅b, ⁅b, e X⁆⁆⁆ = 0
    rw [squareZero_adjoint_twice b (e X) hsq]
    simp only [Ring.lie_def, mul_neg, neg_mul, mul_add, add_mul, ← mul_assoc,
      hsq, zero_mul, hright, neg_zero, add_zero, sub_self]
  · rw [hf, map_add, map_add, map_smul, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie]
    change (1 + b) * e X * (1 - b) =
      e X + ⁅b, e X⁆ + (1 / 2 : ℂ) • ⁅b, ⁅b, e X⁆⁆
    exact squareZero_conjugation_eq_adjoint b (e X) hsq

/-- A square-zero element in a faithful associative realization gives
an elementary Lie automorphism of that same Lie algebra. Its induced
automorphism fixes each element of the enveloping centre. -/
theorem exists_squareZeroLieConjugation
    {g R : Type*} [LieRing g] [LieAlgebra ℂ g] [Ring R] [Algebra ℂ R]
    (e : g →ₗ⁅ℂ⁆ R) (he : Function.Injective e) (Y : g) (hY : e Y * e Y = 0) :
    ∃ f : g ≃ₗ⁅ℂ⁆ g,
      (∀ X, e (f X) = (1 + e Y) * e X * (1 - e Y)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
        TauCeti.UniversalEnvelopingAlgebra.map ℂ f.toLieHom z.val = z.val := by
  let L (Z : g) : g →ₗ[ℂ] g :=
    LinearMap.id + LieAlgebra.ad ℂ g Z +
      (1 / 2 : ℂ) • (LieAlgebra.ad ℂ g Z).comp (LieAlgebra.ad ℂ g Z)
  have hL (Z : g) (hZ : e Z * e Z = 0) (X : g) :
      e (L Z X) = (1 + e Z) * e X * (1 - e Z) := by
    change e (X + ⁅Z, X⁆ + (1 / 2 : ℂ) • ⁅Z, ⁅Z, X⁆⁆) = _
    rw [map_add, map_add, map_smul, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie]
    exact (squareZero_conjugation_eq_adjoint (e Z) (e X) hZ).symm
  let S : R := 1 + e Y
  let T : R := 1 - e Y
  have hST : S * T = 1 := by
    simp only [S, T, add_mul, mul_sub, one_mul, mul_one, hY]
    abel
  have hTS : T * S = 1 := by
    simp only [S, T, sub_mul, mul_add, one_mul, mul_one, hY]
    abel
  have hplus (X : g) : e (L Y X) = S * e X * T := hL Y hY X
  have hminus (X : g) : e (L (-Y) X) = T * e X * S := by
    have hneg : e (-Y) * e (-Y) = 0 := by rw [map_neg, neg_mul_neg, hY]
    simpa only [S, T, map_neg, sub_eq_add_neg, neg_neg] using hL (-Y) hneg X
  let E : g ≃ₗ[ℂ] g :=
    { L Y with
      invFun := L (-Y)
      left_inv := by
        intro X
        apply he
        change e (L (-Y) (L Y X)) = e X
        rw [hminus, hplus]
        calc
          _ = (T * S) * e X * (T * S) := by simp only [mul_assoc]
          _ = _ := by rw [hTS, one_mul, mul_one]
      right_inv := by
        intro X
        apply he
        change e (L Y (L (-Y) X)) = e X
        rw [hplus, hminus]
        calc
          _ = (S * T) * e X * (S * T) := by simp only [mul_assoc]
          _ = _ := by rw [hST, one_mul, mul_one] }
  have hmul (x y : R) : (S * x * T) * (S * y * T) = S * (x * y) * T := by
    calc
      _ = S * x * (T * S) * y * T := by simp only [mul_assoc]
      _ = _ := by rw [hTS, mul_one, mul_assoc S x y]
  let f : g ≃ₗ⁅ℂ⁆ g :=
    { E with
      map_lie' := by
        intro X Z
        apply he
        change e (L Y ⁅X, Z⁆) = e ⁅L Y X, L Y Z⁆
        rw [hplus, LieHom.map_lie, LieHom.map_lie, hplus, hplus]
        simp only [Ring.lie_def, mul_sub, sub_mul, hmul] }
  exact ⟨f, hplus, fun z ↦ enveloping_squareZero_conjugation_center e he Y hY f hplus z⟩

end ClassicalFPP
