import AlgebraicFPP.SpinToralEigenvectors

/-! Clifford multiplication by an axis in the first row.
The extra axis of an odd row preserves every toral eigenvalue. -/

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

open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

open RealFrame
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V}
  {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W}
  {z w : ℂ} {I : Type} {p : I → SpinPlanes n c} {a b : I → ℂ}

theorem RealizesSigns.spare_axis (h : RealizesSigns F G z w p a) (k : Fin n)
    (hk : ∀ i, Sum.inl k ≠ planeStart (p i) ∧ Sum.inl k ≠ planeEnd (p i)) :
    RealizesSigns F G (-z) w p a := by
  obtain ⟨l,hl,he⟩ := h
  let f := dualExchange F G z w (.inl k)
  refine ⟨f l,fun eq ↦ hl (f.injective (eq.trans (map_zero f).symm)),fun i ↦ ?_⟩
  exact (dualExchange_commutes F G z w (p i) (hk i).1 (hk i).2 l).trans
    ((congrArg f (he i)).trans (map_smul f (a i) l))

theorem RealizesSigns.exchange_axis [DecidableEq I] (h : RealizesSigns F G z w p a)
    (hp : SeparatePlanes p) (i : I) (k : Fin n) (hk : planeStart (p i) = Sum.inl k)
    (hb : ∀ j, b j = if i = j then -a j else a j) :
    RealizesSigns F G (-z) w p b := by
  have hr := h.reverse (b := b) hp i ((hb i).trans (if_pos rfl))
    (fun j hj ↦ (hb j).trans (if_neg hj))
  rw [hk] at hr
  exact hr

end ClassicalFPP.SectionSeven.Axes
