import ClassicalFPP.SectionSevenCharacter
import ClassicalFPP.SectionSevenWordAction

/-! The Clifford covariance used in the residual multiplicity calculation. -/

noncomputable section
open scoped Classical TensorProduct
open Module Representation ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y R U : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup U] [Module ℂ U]

namespace Axes
variable (C : Axes c X)

/-- In odd dimension no volume projection is required. -/
def axisEquiv (i : Fin c) : X ≃ₗ[ℂ] X :=
  LinearEquiv.ofLinearMap (C.op i) (-C.op i)
    (LinearMap.ext fun x ↦ by simp [C.square]) (LinearMap.ext fun x ↦ by simp [C.square])

theorem axis_tensor (i : Fin c) (s : Signs c) (T : End ℂ Y) (w : X ⊗[ℂ] Y) :
    (C.axisEquiv i).rTensor Y (TensorProduct.map (C.lift s) T w) =
      ((s.val i).val : ℂ) • TensorProduct.map (C.lift s) T ((C.axisEquiv i).rTensor Y w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearEquiv.rTensor_tmul]
    change C.op i (C.lift s x) ⊗ₜ[ℂ] T y = _ • (C.lift s (C.op i x) ⊗ₜ[ℂ] T y)
    rw [C.coordinate_lift, ← TensorProduct.smul_tmul']
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, smul_add, ha, hb]

end Axes

variable {G : Type*} [Group G] (σ : Representation ℂ G R) (τ : Representation ℂ G U)

/-- Composition by an automorphism commuting with the residual group. -/
def onMultiplicity (C : U ≃ₗ[ℂ] U) (h : ∀ g u, C (τ g u) = τ g (C u)) :
    IntertwiningMap σ τ ≃ₗ[ℂ] IntertwiningMap σ τ where
  toFun T := ⟨C.toLinearMap.comp T.toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
    change C (T (σ g x)) = τ g (C (T x))
    have ht : T (σ g x) = τ g (T x) := LinearMap.congr_fun (T.isIntertwining' g) x
    rw [ht, h]⟩
  invFun T := ⟨C.symm.toLinearMap.comp T.toLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
    change C.symm (T (σ g x)) = τ g (C.symm (T x))
    apply C.injective
    rw [C.apply_symm_apply, h, C.apply_symm_apply]
    exact LinearMap.congr_fun (T.isIntertwining' g) x⟩
  left_inv T := IntertwiningMap.ext (LinearMap.ext fun x ↦ C.symm_apply_apply (T x))
  right_inv T := IntertwiningMap.ext (LinearMap.ext fun x ↦ C.apply_symm_apply (T x))
  map_add' T S := IntertwiningMap.ext (LinearMap.ext fun x ↦ map_add C (T x) (S x))
  map_smul' z T := IntertwiningMap.ext (LinearMap.ext fun x ↦ map_smul C z (T x))

/-- If one row is odd, Clifford multiplication on that row commutes
with the residual spin group. The action of the simultaneous lifts on
the multiplicity space gives the single-generator case of Lemma 7.1. -/
theorem odd_axis_spin (C : Axes c X) (T : Signs c → End ℂ Y)
    (γ : Representation ℂ G (X ⊗[ℂ] Y)) [FiniteDimensional ℂ (IntertwiningMap σ γ)]
    (ρ : Representation ℂ (Signs c) (IntertwiningMap σ γ)) (hc : 0 < c)
    (hd : d = 0 ∨ d % 2 = 1) (ho : d ≠ 0 ∨ c % 2 = 1)
    (hdim : finrank ℂ (IntertwiningMap σ γ) * spinDimension d = spinDimension (c+d) * spinDimension c)
    (comm : ∀ (i : Fin c) (g : G) (w : X ⊗[ℂ] Y),
      (C.axisEquiv i).rTensor Y (γ g w) = γ g ((C.axisEquiv i).rTensor Y w))
    (action : ∀ s m x, ρ s m x = TensorProduct.map (C.lift s) (T s) (m x)) :
    AxisSpin d ρ := by
  refine ⟨hc,hd,hdim,?_,by omega,by omega⟩
  intro _ i
  refine ⟨onMultiplicity σ γ ((C.axisEquiv i).rTensor Y) (comm i), fun s m ↦
    IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
  change (C.axisEquiv i).rTensor Y (ρ s m x) =
    ((s.val i).val : ℂ) • ρ s (onMultiplicity σ γ _ (comm i) m) x
  rw [action, action]
  exact C.axis_tensor i s _ _

end ClassicalFPP.SectionSeven
