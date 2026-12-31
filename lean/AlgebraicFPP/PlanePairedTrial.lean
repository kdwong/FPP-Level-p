import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndCoefficient
import AlgebraicFPP.PlaneProductWeight
import AlgebraicFPP.PlaneEndSubset

/-! Rotation on the tensor product of the even row and the odd spin module. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
namespace PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing
open CompactPlane SpinClifford
variable {r : ℕ} {l : Fin r → ℕ} {j : Fin r}
    {I : Type} [Fintype I] {X Y V 𝔨 : Type} [LieRing 𝔨] [LieAlgebra ℂ 𝔨]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V] {v₀ : V}
    (C : EvenRow (increment l j) v₀) (e : PairedAxes r I)
    (f : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    {Φ : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X} {θ : ℂ}
    {H : Fin r → End ℂ V} {E : Fin r → 𝔨} {K : I → I → 𝔨}
    (π : 𝔨 →ₗ⁅ℂ⁆ End ℂ Y)
    (ht : θ * θ = -1)
    (he : ∀ i v s, π (E i) (f v s) = (-θ/2) • f (H i v) s)
    (ho : ∀ a b, a ≠ b → ∀ v s, π (K a b) (f v s) = f v (planeJ Φ a b s))

def paired (E : Fin r → 𝔨) (K : I → I → 𝔨) (θ : ℂ) (i : Fin r) : 𝔨 :=
  θ • (E i + K (e (i,false)) (e (i,true)))

local notation "T" => fun i ↦ π (paired e E K θ i)

include ht he ho in
theorem tensor_rotation (i : Fin r) (v : V) (s : X) :
    (2:ℂ) • (T) i (f v s) = f (H i v) s + f v (spinWeightOp Φ e θ i s) := by
  have h : e (i,false) ≠ e (i,true) := fun x ↦ Bool.false_ne_true (Prod.mk.inj (e.injective x)).2
  simp only [paired,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,he,ho _ _ h,
    smul_add,spinWeightOp,smul_smul]
  rw [show (2:ℂ) * (θ * (-θ/2)) = 1 by linear_combination -ht,one_smul]

include ht he ho
theorem paired_rotation (hH : C.HasTorus H) :
    RotationLaw C e f Φ θ (T) := by
  intro w v hv s i
  rw [tensor_rotation e f π ht he ho,hH _ _ hv,map_smul,LinearMap.smul_apply]

theorem paired_weights (hH : C.HasTorus H) (hs : Function.Surjective (TensorProduct.lift f)) :
    WeightSpan l j (T) := by
  exact compact_span C Φ e ht (TensorProduct.lift f) hs H hH (tensor_rotation e f π ht he ho)

omit ht in
theorem paired_row (hH : C.HasTorus H) (i : Fin r) (w : Fin r → ℤ) (v : V)
    (hv : v ∈ C.space w) :
    Row Φ (endAxes e i) (π (E i)) (fun s t ↦ π (K s t)) θ ((w i:ℂ)/2) (f v) := by
  refine ⟨fun s ↦ ?_,fun a _ b _ hab s ↦ ho a b hab v s⟩
  rw [he,hH _ _ hv,map_smul,LinearMap.smul_apply,smul_smul]
  congr 1
  ring

#print axioms paired_row
#print axioms paired_rotation
#print axioms paired_weights
end PlaneEnd
end ClassicalFPP.SectionSeven
