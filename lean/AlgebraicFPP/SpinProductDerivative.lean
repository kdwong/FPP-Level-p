import AlgebraicFPP.SpinVectorDerivative
import AlgebraicFPP.SpinAgreementRotations

/-! Differentiating both factors on the direct product of compact spin groups. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open Variation

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

def PlaneDerivative (σ : Representation ℂ (spinProduct n c) V)
    (T : SpinPlanes n c → End ℂ V) : Prop :=
  ∀ i v, Derivative (fun t ↦ σ (spinRotation i t) v) (T i v)

def pairGenerator (T : SpinPlanes n c → End ℂ V) (S : SpinPlanes n c → End ℂ W)
    (i : SpinPlanes n c) : End ℂ (V ⊗[ℂ] W) :=
  (T i).rTensor W + (S i).lTensor V

theorem pairGenerator_tmul (T : SpinPlanes n c → End ℂ V)
    (S : SpinPlanes n c → End ℂ W) (i : SpinPlanes n c) (v : V) (w : W) :
    pairGenerator T S i (v ⊗ₜ[ℂ] w) = T i v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] S i w := rfl

theorem PlaneDerivative.tensor [FiniteDimensional ℂ V]
    {σ : Representation ℂ (spinProduct n c) V} {τ : Representation ℂ (spinProduct n c) W}
    {T : SpinPlanes n c → End ℂ V} {S : SpinPlanes n c → End ℂ W}
    (h : PlaneDerivative σ T) (g : PlaneDerivative τ S) :
    PlaneDerivative (σ.tprod τ) (pairGenerator T S) := by
  intro i x
  induction x using TensorProduct.induction_on with
  | zero =>
    intro l
    simpa only [map_zero] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  | tmul v w =>
    rw [pairGenerator_tmul]
    have hv := (h i v).tensor (g i w)
    rw [spinRotation_zero,map_one,map_one,End.one_apply,End.one_apply] at hv
    exact hv
  | add x y hx hy =>
    intro l
    simp only [map_add]
    exact (hx l).add (hy l)

def firstGenerator (r : Fin n → Fin n → End ℂ V) : SpinPlanes n c → End ℂ V
  | .inl p => r p.val.1 p.val.2
  | .inr _ => 0

def secondGenerator (r : Fin c → Fin c → End ℂ W) : SpinPlanes n c → End ℂ W
  | .inl _ => 0
  | .inr p => r p.val.1 p.val.2

theorem derivative_first {σ : Representation ℂ (compactSpin (Fin n)) V}
    {T : Fin n → Fin n → End ℂ V}
    (h : ∀ i j (hij : i ≠ j) (v : V), Derivative
      (fun t ↦ σ (coordinatePlane hij (Multiplicative.ofAdd t)) v) (T i j v)) :
    PlaneDerivative (σ.comp (MonoidHom.fst (compactSpin (Fin n)) (compactSpin (Fin c))))
      (firstGenerator T) := by
  intro i v
  cases i with
  | inl p => exact h _ _ p.property v
  | inr p =>
    intro l
    change HasDerivAt (fun _ : ℝ ↦ l (σ 1 v)) (l 0) 0
    rw [map_zero]
    exact hasDerivAt_const _ _

theorem derivative_second {τ : Representation ℂ (compactSpin (Fin c)) W}
    {S : Fin c → Fin c → End ℂ W}
    (h : ∀ i j (hij : i ≠ j) (w : W), Derivative
      (fun t ↦ τ (coordinatePlane hij (Multiplicative.ofAdd t)) w) (S i j w)) :
    PlaneDerivative (τ.comp (MonoidHom.snd (compactSpin (Fin n)) (compactSpin (Fin c))))
      (secondGenerator S) := by
  intro i w
  cases i with
  | inr p => exact h _ _ p.property w
  | inl p =>
    intro l
    change HasDerivAt (fun _ : ℝ ↦ l (τ 1 w)) (l 0) 0
    rw [map_zero]
    exact hasDerivAt_const _ _

theorem derivative_largeRow (n c : ℕ) :
    PlaneDerivative (largeRow n c) (firstGenerator definingGenerator) :=
  derivative_first fun _ _ hij ↦ vector_plane_derivative hij

theorem derivative_smallRow (n c : ℕ) :
    PlaneDerivative (smallRow n c) (secondGenerator definingGenerator) :=
  derivative_second fun _ _ hij ↦ vector_plane_derivative hij

theorem derivative_spin_rows [FiniteDimensional ℂ V]
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
    (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W) (ε δ : ℂ) :
    PlaneDerivative ((firstRow c F ε).tprod (secondRow n G δ))
      (pairGenerator (firstGenerator (rowGenerator F ε)) (secondGenerator (rowGenerator G δ))) :=
  (derivative_first (σ := compactRow F ε) (T := rowGenerator F ε)
    (fun _ _ h ↦ row_plane_derivative F ε h)).tensor
      (derivative_second (τ := compactRow G δ) (S := rowGenerator G δ)
        (fun _ _ h ↦ row_plane_derivative G δ h))

end ClassicalFPP.SectionSeven.Axes
