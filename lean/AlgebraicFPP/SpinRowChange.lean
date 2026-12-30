import SharedGK.Modules.Basic
import AlgebraicFPP.SpinSimultaneous
import AlgebraicFPP.SpinRealFrameAction
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Restrict the change between the paired and real coordinates to one
entire factor. The invariant symmetric form identifies the real-coordinate
action with its contragredient. -/

noncomputable section
open Matrix Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 756000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes

variable {n c : ℕ} {L R : Type}

variable {J I B : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B]

structure FullRow (b : J → Bool) (z : Bool) (u : I → J) : Prop where
  inj : Function.Injective u
  same : ∀ i, b (u i) = z
  cover : ∀ j, b j = z → j ∈ Set.range u

def PreservesRows (b : J → Bool) (T : Matrix J J ℂ) : Prop :=
  ∀ i j, b i ≠ b j → T i j = 0

variable {u : I → J} {v : B → J} {b : J → Bool} {z : Bool}

theorem FullRow.product {H : Type} (hu : FullRow b z u) (hv : FullRow b z v)
    (w : H → J) {M : Matrix J J ℂ} (N : Matrix J J ℂ) (hM : PreservesRows b M) :
    M.submatrix u v * N.submatrix v w = (M * N).submatrix u w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  refine Fintype.sum_of_injective v hv.inj _ _ ?_ (fun _ ↦ rfl)
  intro k hk
  rw [hM (u i) k (fun h ↦ hk (hv.cover k (h.symm.trans (hu.same i)))), zero_mul]

theorem FullRow.identity (hu : FullRow b z u) :
    (1 : Matrix J J ℂ).submatrix u u = 1 := by
  ext
  simp [Matrix.one_apply,hu.inj.eq_iff]

section
variable (hu : FullRow b z u) (hv : FullRow b z v)
  {T U : Matrix J J ℂ} (ht : PreservesRows b T) (hs : PreservesRows b U)
  (h₁ : U * T = 1) (h₂ : T * U = 1)

def rowChange : (I → ℂ) ≃ₗ[ℂ] (B → ℂ) where
  toFun := (T.submatrix v u).mulVec
  invFun := (U.submatrix u v).mulVec
  left_inv x := by
    rw [mulVec_mulVec,hu.product hv u T hs,h₁,hu.identity,one_mulVec]
  right_inv x := by
    rw [mulVec_mulVec,hv.product hu v U ht,h₂,hv.identity,one_mulVec]
  map_add' := mulVec_add _
  map_smul' := fun t y ↦ mulVec_smul _ _ _

theorem rowChange_action {X Y : Matrix J J ℂ} (hx : PreservesRows b X)
    (h : X * T = T * Y) (w : I → ℂ) :
    (X.submatrix v v) *ᵥ rowChange hu hv ht hs h₁ h₂ w =
      rowChange hu hv ht hs h₁ h₂ (Y.submatrix u u *ᵥ w) := by
  change (X.submatrix v v) *ᵥ ((T.submatrix v u) *ᵥ w) =
    (T.submatrix v u) *ᵥ (Y.submatrix u u *ᵥ w)
  rw [mulVec_mulVec,mulVec_mulVec,hv.product hv u T hx,hv.product hu u Y ht,h]

end

theorem RealFrame.small_action [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (f : RealFrame L R n c) (p : SpinPlanes n c) (w : Fin c → ℂ) :
    (skewUnit (f.axis (RealFrame.planeStart p)) (f.axis (RealFrame.planeEnd p))).submatrix
      (fun i ↦ f.axis (.inr i)) (fun i ↦ f.axis (.inr i)) *ᵥ w =
      secondGenerator (n := n) definingGenerator p w := by
  cases p with
  | inl p =>
    have h : (skewUnit (f.axis (.inl p.val.1)) (f.axis (.inl p.val.2))).submatrix
        (fun i ↦ f.axis (.inr i)) (fun i ↦ f.axis (.inr i)) = 0 := by
      ext
      simp [skewUnit,Matrix.single_apply]
    rw [RealFrame.planeStart, RealFrame.planeEnd,h,zero_mulVec]
    rfl
  | inr p =>
    have h : (skewUnit (f.axis (.inr p.val.1)) (f.axis (.inr p.val.2))).submatrix
        (fun i ↦ f.axis (.inr i)) (fun i ↦ f.axis (.inr i)) =
        skewUnit p.val.1 p.val.2 := by
      ext
      simp [skewUnit,Matrix.single_apply]
    rw [RealFrame.planeStart,RealFrame.planeEnd,h,secondGenerator,definingGenerator_apply]
    ext k
    simp [skewUnit,sub_mulVec,single_mulVec,Pi.basisFun_apply, Pi.single_apply,Function.update_apply,eq_comm]

open CompactFactor Variation Langlands.LinearAlgebraicGroups
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (I → ℂ))

theorem dual_small_of_skew (e : (I → ℂ) ≃ₗ[ℂ] (Fin c → ℂ))
    (M : SpinPlanes n c → Matrix (Fin c) (Fin c) ℂ)
    (hs : ∀ p, (M p).transpose = -(M p))
    (hv : ∀ p x, (M p) *ᵥ x = secondGenerator (n := n) definingGenerator p x)
    (ha : ∀ p y, (M p) *ᵥ e y = e (infinitesimal a (D p) y)) :
    DualPlaneType D a (smallRow n c) := by
  let l := (dotProductEquiv ℂ (Fin c)).trans e.dualMap
  refine ⟨l,fun p x ↦ ?_⟩
  have he : (-(infinitesimal a (D p)).dualMap) (l x) =
      l (secondGenerator (n := n) definingGenerator p x) := by
    apply LinearMap.ext
    intro y
    change -(x ⬝ᵥ e (infinitesimal a (D p) y)) =
      (secondGenerator (n := n) definingGenerator p x) ⬝ᵥ e y
    rw [← ha,← hv,dotProduct_comm ((M p) *ᵥ x),← dotProduct_transpose_mulVec,hs,
      neg_mulVec,dotProduct_neg,neg_neg]
  rw [he]
  exact (derivative_smallRow n c p x).linear l.toLinearMap

end ClassicalFPP.SectionSeven.Axes
