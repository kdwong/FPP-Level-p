import SharedGK.Modules.Basic
import ClassicalFPP.RationalPointSeparation
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! Finite tensor products of affine coordinate algebras. -/

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

open Algebra.TensorProduct

/-- The tensor product of a finite ordered family of complex algebras. -/
def finiteCoordinateTensor : (n : ℕ) → (Fin n → CommAlgCat ℂ) → CommAlgCat ℂ
  | 0, _ => CommAlgCat.of ℂ ℂ
  | n + 1, F =>
    CommAlgCat.of ℂ (F 0 ⊗[ℂ] finiteCoordinateTensor n (fun i ↦ F i.succ))

/-- The induced algebra map from a finite tensor product. -/
def finiteCoordinateTensorLift {T : Type} [CommRing T] [Algebra ℂ T] :
    (n : ℕ) → (F : Fin n → CommAlgCat ℂ) →
    (∀ i, F i →ₐ[ℂ] T) → finiteCoordinateTensor n F →ₐ[ℂ] T
  | 0, _, _ => Algebra.ofId ℂ T
  | n + 1, F, f => lift (f 0) (finiteCoordinateTensorLift n (fun i ↦ F i.succ)
      (fun i ↦ f i.succ)) (fun _ _ ↦ Commute.all _ _)

/-- Inclusion of a factor in a finite tensor product. -/
def finiteCoordinateTensorInclusion :
    (n : ℕ) → (F : Fin n → CommAlgCat ℂ) → (i : Fin n) →
    F i →ₐ[ℂ] finiteCoordinateTensor n F
  | 0, _, i => isEmptyElim i
  | n + 1, F, i => Fin.cases includeLeft
      (fun j ↦ includeRight.comp (finiteCoordinateTensorInclusion n (fun i ↦ F i.succ) j)) i

theorem finiteCoordinateTensorLift_inclusion {T : Type} [CommRing T] [Algebra ℂ T]
    (n : ℕ) (F : Fin n → CommAlgCat ℂ) (f : ∀ i, F i →ₐ[ℂ] T) (i : Fin n) :
    (finiteCoordinateTensorLift n F f).comp (finiteCoordinateTensorInclusion n F i) = f i := by
  induction n with
  | zero => exact isEmptyElim i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (lift (f 0) _ _).comp includeLeft = f 0
      exact lift_comp_includeLeft _ _ _
    · let E := fun x : Fin n ↦ F x.succ
      let h := fun x : Fin n ↦ f x.succ
      change (lift (f 0) (finiteCoordinateTensorLift n E h) _).comp
        (includeRight.comp (finiteCoordinateTensorInclusion n E j)) = f j.succ
      rw [← AlgHom.comp_assoc, lift_comp_includeRight', ih]

private theorem tensorPointEvaluation {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (p : A →ₐ[ℂ] ℂ) (q : B →ₐ[ℂ] ℂ)
    (z : A ⊗[ℂ] B) :
    p (LinearMap.tensorComponent q.toLinearMap z) = lift p q (fun _ _ ↦ Commute.all _ _) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [LinearMap.tensorComponent_tmul, mul_comm]

private theorem tensorPointSeparation {A B U V : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (p : U → A →ₐ[ℂ] ℂ) (q : V → B →ₐ[ℂ] ℂ)
    (hp : ∀ a b : A, (∀ i, p i a = p i b) → a = b)
    (hq : ∀ a b : B, (∀ j, q j a = q j b) → a = b)
    (x y : A ⊗[ℂ] B) (h : ∀ i j, lift (p i) (q j) (fun _ _ ↦ Commute.all _ _) x =
      lift (p i) (q j) (fun _ _ ↦ Commute.all _ _) y) : x = y := by
  apply (TensorProduct.comm ℂ A B).injective
  apply CompactHecke.tensor_eq_of_components
  intro f
  apply hq
  intro j
  have he (z : A ⊗[ℂ] B) :
      q j (LinearMap.tensorComponent f (TensorProduct.comm ℂ A B z)) =
        f (LinearMap.tensorComponent (q j).toLinearMap z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul z w =>
      simp [LinearMap.tensorComponent_tmul, smul_eq_mul, mul_comm]
  rw [he, he]
  congr 1
  apply hp
  intro i
  rw [tensorPointEvaluation, tensorPointEvaluation]
  exact h i j

/-- Products of separating families of points separate the finite tensor product. -/
theorem finiteCoordinateTensor_lifts_separate (n : ℕ) (F : Fin n → CommAlgCat ℂ)
    (U : Fin n → Type) (p : ∀ i, U i → F i →ₐ[ℂ] ℂ)
    (hp : ∀ i (a b : F i), (∀ j, p i j a = p i j b) → a = b)
    (x y : finiteCoordinateTensor n F) (h : ∀ u : ∀ i, U i,
      finiteCoordinateTensorLift n F (fun i ↦ p i (u i)) x =
        finiteCoordinateTensorLift n F (fun i ↦ p i (u i)) y) : x = y := by
  induction n with
  | zero => exact h (fun i ↦ Fin.elim0 i)
  | succ n ih =>
    let q (v : ∀ i : Fin n, U i.succ) :=
      finiteCoordinateTensorLift n (fun i ↦ F i.succ) (fun i ↦ p i.succ (v i))
    apply tensorPointSeparation (p 0) q (hp 0)
    · exact ih (fun i ↦ F i.succ) (fun i ↦ U i.succ) (fun i ↦ p i.succ) (fun i ↦ hp i.succ)
    · intro u v
      let L (a : F 0 →ₐ[ℂ] ℂ) (b : finiteCoordinateTensor n (fun i ↦ F i.succ) →ₐ[ℂ] ℂ) :=
        lift a b (fun _ _ ↦ Commute.all _ _)
      have he : L (p 0 (Fin.cons u v 0)) (q (fun i ↦ Fin.cons u v i.succ)) = L (p 0 u) (q v) :=
        congrArg₂ L (congrArg (p 0) (Fin.cons_zero u v))
          (congrArg q (funext (Fin.cons_succ u v)))
      have hh := h (Fin.cons u v)
      change L (p 0 (Fin.cons u v 0)) (q (fun i ↦ Fin.cons u v i.succ)) x =
        L (p 0 (Fin.cons u v 0)) (q (fun i ↦ Fin.cons u v i.succ)) y at hh
      rw [he] at hh
      exact hh
/-- Evaluations separate the finite tensor product of algebras that are
 each separated by their complex points. -/
theorem finiteCoordinateTensor_pointSeparation (n : ℕ) (F : Fin n → CommAlgCat ℂ)
    (hF : ∀ i, AlgebraicPointsSeparate (F i)) :
    AlgebraicPointsSeparate (finiteCoordinateTensor n F) := by
  intro x y h
  exact finiteCoordinateTensor_lifts_separate n F (fun i ↦ F i →ₐ[ℂ] ℂ)
    (fun _ p ↦ p) hF x y (fun u ↦ h (finiteCoordinateTensorLift n F u))
end ClassicalFPP
