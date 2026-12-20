import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.CompactAlgebraicCoordinateFunctional
import ClassicalFPP.RationalPoints
import ClassicalFPP.ComplexCoordinateConjugation
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

open scoped ComplexConjugate TensorProduct
open TauCeti.Comodule
open WithConv ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

section FinitelySupported

variable {I U W : Type*} [DecidableEq I]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The sum of a sesquilinear pairing over finitely supported
coordinates. -/
def finitelySupportedPairing (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] W) :
    (I →₀ U) →ₗ⋆[ℂ] (I →₀ U) →ₗ[ℂ] W :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ x.sum (fun i u ↦ b u (y i)))
    (by
      intro x y z
      rw [Finsupp.sum_add_index' (fun i ↦ by simp) (fun i a b' ↦ by simp)])
    (by
      intro c x y
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
      simp only [Finsupp.sum, map_smulₛₗ, LinearMap.smul_apply, Finset.smul_sum])
    (by
      intro x y z
      simp only [Finsupp.sum, Finsupp.add_apply, map_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [RingHom.id_apply, Finsupp.sum, Finsupp.smul_apply, map_smul, Finset.smul_sum])

@[simp] theorem finitelySupportedPairing_apply (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] W) (x y : I →₀ U) :
    finitelySupportedPairing b x y = x.sum (fun i u ↦ b u (y i)) := rfl

theorem finitelySupportedPairing_symm (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hb : b.IsSymm) :
    (finitelySupportedPairing (I := I) b).IsSymm := by
  constructor
  intro x y
  simp only [finitelySupportedPairing_apply]
  rw [Finsupp.sum_of_support_subset x Finset.subset_union_left
      (fun i u ↦ b u (y i)) (fun _ _ ↦ by simp),
    Finsupp.sum_of_support_subset y Finset.subset_union_right
      (fun i u ↦ b u (x i)) (fun _ _ ↦ by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hb.eq (x i) (y i)

theorem finitelySupportedPairing_positive (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (hb : ∀ u, u ≠ 0 → 0 < (b u u).re)
    (x : I →₀ U) (hx : x ≠ 0) :
    0 < (finitelySupportedPairing b x x).re := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (Finsupp.ext h)
  simp only [finitelySupportedPairing_apply, Finsupp.sum, Complex.re_sum]
  exact Finset.sum_pos' (fun j hj ↦ (hb _ (Finsupp.mem_support_iff.mp hj)).le)
    ⟨i, Finsupp.mem_support_iff.mpr hi, hb _ hi⟩

end FinitelySupported

namespace RationalComodule

variable {K A V E I : Type*} [Group K] [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E] [DecidableEq I]

/-- A vector's translated evaluations in a fixed inducing basis are
encoded by finitely many coordinate functions. -/
def translatedCoefficientRows (c : TauCeti.Comodule ℂ A V) (ε : V →ₗ[ℂ] E)
    (b : Module.Basis I ℂ E) : V →ₗ[ℂ] I →₀ A :=
  (Finsupp.mapRange.linearMap ((TensorProduct.lid ℂ A).toLinearMap)).comp
    ((TensorProduct.finsuppLeft ℂ ℂ ℂ A I).toLinearMap.comp
      (((b.repr.toLinearMap.comp ε).rTensor A).comp c.coact))

/-- Evaluating a coordinate row at a compact point recovers the original
inducing evaluation in the chosen basis. -/
theorem translatedCoefficientRows_atPoint
    (c : TauCeti.Comodule ℂ A V) (ε : V →ₗ[ℂ] E) (b : Module.Basis I ℂ E)
    (p : A →ₐ[ℂ] ℂ) (v : V) (i : I) :
    p (translatedCoefficientRows c ε b v i) = b.repr (ε (atPoint p c v)) i := by
  rw [show atPoint p c v = LinearMap.tensorComponent p.toLinearMap (c.coact v) from rfl]
  unfold translatedCoefficientRows
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply]
  generalize c.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul u a =>
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.finsuppLeft_apply_tmul_apply,
      TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, LinearMap.tensorComponent_tmul,
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [mul_comm] <;> rfl

/-- The compact reference form on a rational realization is obtained
from the positive functional on its regular coefficients. No
invariance of the auxiliary form on the inducing fibre is required. -/
theorem exists_coordinate_compact_reference_form
    (c : TauCeti.Comodule ℂ A V) (ε : V →ₗ[ℂ] E) (b : Module.Basis I ℂ E)
    (s : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hsep : ∀ a b, (∀ k, (s k).ofConv a = (s k).ofConv b) → a = b)
    (hε : ∀ v, (∀ k, ε (atPoint (s k).ofConv c v) = 0) → v = 0)
    (γ : CoordinateConjugation A)
    (hstar : ∀ k a, (s k).ofConv (γ.equiv a) = conj ((s k).ofConv a))
    (Λ : A →ₗ[ℂ] ℂ) (hreal : ∀ a, Λ (γ.equiv a) = conj (Λ a))
    (hΛ : ∀ a, a ≠ 0 → 0 < (Λ (γ.equiv a * a)).re)
    (htr : ∀ (k : K) (a : A),
      Λ (atPoint (s k).ofConv (inferInstance : TauCeti.Comodule ℂ A A) a) = Λ a) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ (∀ v, v ≠ 0 → 0 < (H v v).re) ∧
      (∀ k x y, H (atPoint (s k).ofConv c x) (atPoint (s k).ofConv c y) = H x y) ∧
      ∃ Λf : (K → ℂ) →ₗ[ℂ] ℂ, ∀ x y,
        H x y = Λf (fun k ↦ finitelySupportedPairing (innerₛₗ ℂ)
          (b.repr (ε (atPoint (s k).ofConv c x)))
          (b.repr (ε (atPoint (s k).ofConv c y)))) := by
  let T := translatedCoefficientRows c ε b
  let B := coordinateFunctionalForm γ Λ
  let H := ((finitelySupportedPairing (I := I) B).comp T).compl₂ T
  have heval (v : V) (i : I) (k : K) :
      (s k).ofConv (T v i) = b.repr (ε (atPoint (s k).ofConv c v)) i :=
    translatedCoefficientRows_atPoint c ε b (s k).ofConv v i
  have hT : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    change T v = 0 at hv
    apply hε
    intro k
    apply b.repr.injective
    ext i
    rw [← heval, hv]
    simp
  have hrow (k : K) (x : V) :
      T (atPoint (s k).ofConv c x) =
        Finsupp.mapRange.linearMap
          (atPoint (s k).ofConv (inferInstance : TauCeti.Comodule ℂ A A)) (T x) := by
    ext i
    apply hsep
    intro l
    rw [heval, ← atPoint_convMul, ← map_mul, ← heval]
    change (s (l * k)).ofConv (T x i) =
      (s l).ofConv (atPoint (s k).ofConv (inferInstance : TauCeti.Comodule ℂ A A) (T x i))
    exact (regular_eval_atPoint_mul s l k (T x i)).symm
  have hInv (k : K) (a b : A) :
      B (atPoint (s k).ofConv (inferInstance : TauCeti.Comodule ℂ A A) a)
        (atPoint (s k).ofConv (inferInstance : TauCeti.Comodule ℂ A A) b) = B a b := by
    let p := (s k).ofConv
    let r := atPoint p (inferInstance : TauCeti.Comodule ℂ A A)
    have hmul (a b : A) : r (a * b) = r a * r b := by
      change atPoint p _ (a * b) = atPoint p _ a * atPoint p _ b
      simp only [← regularTranslation_apply, map_mul]
    have hconj (a : A) : r (γ.equiv a) = γ.equiv (r a) := by
      apply hsep
      intro l
      change (s l).ofConv (r (γ.equiv a)) = (s l).ofConv (γ.equiv (r a))
      change (s l).ofConv (atPoint p _ (γ.equiv a)) =
        (s l).ofConv (γ.equiv (atPoint p _ a))
      rw [hstar, regular_eval_atPoint_mul s l k, regular_eval_atPoint_mul s l k, hstar]
    change Λ (γ.equiv (r a) * r b) = Λ (γ.equiv a * b)
    rw [← hconj, ← hmul, htr]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · constructor
    intro x y
    exact (finitelySupportedPairing_symm B (coordinateFunctionalForm_symm γ Λ hreal)).eq (T x) (T y)
  · intro v hv
    exact finitelySupportedPairing_positive B hΛ (T v) (fun h ↦ hv (hT (h.trans T.map_zero.symm)))
  · intro k x y
    change finitelySupportedPairing B (T (atPoint (s k).ofConv c x)) (T (atPoint (s k).ofConv c y)) = _
    rw [hrow, hrow]
    change finitelySupportedPairing B _ _ = finitelySupportedPairing B (T x) (T y)
    simp only [finitelySupportedPairing_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
    rw [Finsupp.sum_mapRange_index]
    · simp only [hInv]
    · intro i
      simp
  · let ev : A →ₗ[ℂ] K → ℂ :=
      { toFun := fun a k ↦ (s k).ofConv a
        map_add' := fun a b ↦ funext fun k ↦ map_add _ _ _
        map_smul' := fun c a ↦ funext fun k ↦ map_smul _ _ _ }
    have hi : Function.Injective ev := fun a b h ↦ hsep a b (congrFun h)
    let Λf := Λ.comp ev.leftInverse
    refine ⟨Λf, fun x y ↦ ?_⟩
    let a : A := (T x).sum (fun i z ↦ γ.equiv z * T y i)
    have ha (k : K) : ev a k = finitelySupportedPairing (innerₛₗ ℂ)
          (b.repr (ε (atPoint (s k).ofConv c x))) (b.repr (ε (atPoint (s k).ofConv c y))) := by
      have hx : Finsupp.mapRange (s k).ofConv ((s k).ofConv.map_zero) (T x) =
          b.repr (ε (atPoint (s k).ofConv c x)) := Finsupp.ext (fun i ↦ heval x i k)
      have hy : Finsupp.mapRange (s k).ofConv ((s k).ofConv.map_zero) (T y) =
          b.repr (ε (atPoint (s k).ofConv c y)) := Finsupp.ext (fun i ↦ heval y i k)
      rw [← hx, ← hy]
      change (s k).ofConv ((T x).sum (fun i z ↦ γ.equiv z * T y i)) = _
      simp only [finitelySupportedPairing_apply, Finsupp.mapRange_apply]
      rw [Finsupp.sum_mapRange_index, map_finsuppSum]
      · simp only [map_mul, hstar, innerₛₗ_apply_apply, RCLike.inner_apply']
      · intro i
        simp
    rw [← funext ha]
    change finitelySupportedPairing B (T x) (T y) = Λ (ev.leftInverse (ev a))
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)]
    simp only [a, finitelySupportedPairing_apply, map_finsuppSum, B, coordinateFunctionalForm,
      LinearMap.mk₂'ₛₗ_apply]

end RationalComodule

end ClassicalFPP

