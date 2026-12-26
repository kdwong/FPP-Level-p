import ClassicalFPP.SectionSevenWords
import Mathlib.RingTheory.Flat.Basic

/-! Restriction of the simultaneous lifts to any chosen half-spin factors. -/

noncomputable section
open scoped Classical TensorProduct
open Module Representation
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSeven

variable {c : ℕ} {X Y U V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]

/-- A subspace stable under the even Clifford lifts. -/
structure SignFactor (C : Axes c X) (U : Type*) [AddCommGroup U] [Module ℂ U] where
  inclusion : U →ₗ[ℂ] X
  injective : Function.Injective inclusion
  action : Signs c → End ℂ U
  equivariant : ∀ s u, inclusion (action s u) = C.lift s (inclusion u)

namespace SignFactor

def full (C : Axes c X) : SignFactor C X where
  inclusion := LinearMap.id
  injective := Function.injective_id
  action := C.lift
  equivariant _ _ := rfl

variable {C : Axes c X} {D : Axes c Y}
    (A : SignFactor C U) (B : SignFactor D V)

def includeTensor := TensorProduct.map A.inclusion B.inclusion

theorem faithful : Function.Injective (A.includeTensor B) :=
  TensorProduct.map_injective_of_flat_flat _ _ A.injective B.injective

theorem tensor_equivariant (s : Signs c) (w : U ⊗[ℂ] V) :
    A.includeTensor B (TensorProduct.map (A.action s) (B.action s) w) =
    C.simultaneous D s (A.includeTensor B w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [includeTensor, Axes.simultaneous_pure, A.equivariant, B.equivariant]
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The diagonal action on the pair of spinors. -/
def representation : Representation ℂ (Signs c) (U ⊗[ℂ] V) where
  toFun s := TensorProduct.map (A.action s) (B.action s)
  map_one' := LinearMap.ext fun w ↦ A.faithful B (by
    change A.includeTensor B (TensorProduct.map (A.action 1) (B.action 1) w) =
      A.includeTensor B w
    rw [A.tensor_equivariant, map_one, End.one_apply])
  map_mul' s t := LinearMap.ext fun w ↦ A.faithful B (by
    change A.includeTensor B (TensorProduct.map (A.action (s*t)) (B.action (s*t)) w) =
      A.includeTensor B (TensorProduct.map (A.action s) (B.action s)
        (TensorProduct.map (A.action t) (B.action t) w))
    rw [A.tensor_equivariant, A.tensor_equivariant, A.tensor_equivariant, map_mul, End.mul_apply])

theorem pure (s : Signs c) (u : U) (v : V) :
    A.representation B s (u ⊗ₜ[ℂ] v) = A.action s u ⊗ₜ[ℂ] B.action s v := rfl

theorem scalar {s : Signs c} {a b : ℂ}
    (ha : A.action s = a • (1 : End ℂ U)) (hb : B.action s = b • (1 : End ℂ V)) :
    A.representation B s = (a*b) • (1 : End ℂ _) := by
  apply TensorProduct.ext'
  intro u v
  rw [A.pure, ha, hb]
  simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, mul_comm]

end SignFactor
end ClassicalFPP.SectionSeven
