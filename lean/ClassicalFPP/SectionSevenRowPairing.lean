import ClassicalFPP.SectionSevenEvenTorus
import ClassicalFPP.SectionSevenMultiplicity
import ClassicalFPP.SectionSevenCoupling

/-! Transposition of the simultaneous rotations in the two compact
rows. The chosen coordinates of the dual tensor have the transpose
Cartan operators. -/

noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {A X V R M G N : Type} [Fintype A] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup R] [Module ℂ R] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]

/-- Dual coordinates on a tensor, with the simultaneous Cartan
operators on its two rows. -/
structure RowPairing (q : Dual ℂ M ≃ₗ[ℂ] V ⊗[ℂ] X)
    (b : V →ₗ[ℂ] X →ₗ[ℂ] M) (H : Fin r → End ℂ V) (J : Fin r → End ℂ X) : Prop where
  spans : Function.Surjective (TensorProduct.lift b)
  transpose : ∀ i z v x, q.symm (diagonal (H i) (J i) z) (b v x) =
    q.symm z (b (H i v) x) + q.symm z (b v (J i x))

variable {q : Dual ℂ M ≃ₗ[ℂ] V ⊗[ℂ] X} {b : V →ₗ[ℂ] X →ₗ[ℂ] M}
  {H : Fin r → End ℂ V} {J : Fin r → End ℂ X}
  {l : Fin r → ℕ} {u : V} {U : EvenRow l u}

theorem RowPairing.ext (h : RowPairing q b H J) (U : EvenRow l u)
    {f g : Dual ℂ M}
    (he : ∀ w, ∀ v ∈ U.space w, ∀ x, f (b v x) = g (b v x)) : f = g := by
  apply LinearMap.ext
  intro y
  obtain ⟨t,rfl⟩ := h.spans y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add,ht,ht']
  | tmul v x =>
    rw [TensorProduct.lift.tmul]
    by_contra hn
    let T := (f - g).comp (b.flip x)
    have hv : T v ≠ 0 := sub_ne_zero.mpr hn
    obtain ⟨w,v',hv',ht⟩ := U.component T hv
    exact ht (sub_eq_zero.mpr (he w v' hv' x))

variable {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {β : Representation ℂ G R}

/-- The exponent of the positive initial string determines the
weight of the transpose of evaluation. -/
theorem RowPairing.initial_weight (h : RowPairing q b H (spinWeightOp F e θ))
    (hH : U.HasTorus H) (T : PlaneRestriction U F e θ β N)
    (m : N) (f : Dual ℂ R) (a : Dual ℂ M)
    (hval : ∀ v x, a (b v x) = f (T.coefficient m 1 0 v x)) (i : Fin r) :
    diagonal (H i) (spinWeightOp F e θ i) (q a) =
      ((2 * (l i : ℤ) : ℤ) : ℂ) • q a := by
  apply q.symm.injective
  apply h.ext U
  intro w v hv x
  rw [h.transpose,q.symm_apply_apply,map_smul,q.symm_apply_apply,
    hH w v hv,map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,
    hval,hval]
  have hr := congrArg f (T.rotations m 1 0 w v hv x i)
  simpa only [map_add,map_smul,stringWeight,Pi.one_apply,Pi.zero_apply,Units.val_one,
    Nat.cast_zero,mul_zero,add_zero,one_mul] using hr

end ClassicalFPP.SectionSeven
