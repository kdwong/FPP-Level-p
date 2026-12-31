import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndLowering

/-! Evaluation of the reverse Clifford contraction. Both choices of
square root of minus one are allowed. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd

variable {I : Type} [Fintype I] {X W : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W]
variable {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X} {D : Finset I} {E : End ℂ W} {K : I → I → End ℂ W} {θ q : ℂ}
    {p : X →ₗ[ℂ] W} {L : I → End ℂ W}


variable {V : Type} [AddCommGroup V] [Module ℂ V] {φ : W →ₗ[ℂ] V}
    {i j : I} {b k : ℕ} {x : ℂ} {s : X}

/-- Parabolic action on the paired block and the remaining axes. -/
structure Evaluation (D : Finset I) (E : End ℂ W) (K : I → I → End ℂ W) (θ : ℂ)
    (L : I → End ℂ W) (φ : W →ₗ[ℂ] V) (i j : I) (b : ℕ) (x : ℂ) : Prop where
  paired : ∀ w, φ (L i w) + θ • φ (L j w) =
    (2*x+2*b) • φ w - θ • φ (E w) + θ • φ (K i j w)
  residual : ∀ a ∈ D, a ≠ i → a ≠ j → ∀ w, φ (L a w) =
    φ (K i a w) - θ • φ (K j a w)

theorem coordinate_pair (hθ : θ * θ = -1) (hz : isotropic F i j θ s = 0) :
    coordinate F j s = θ • coordinate F i s := by
  have hh := congrArg (fun x : X ↦ θ • x) hz
  simp only [isotropic,LinearMap.add_apply,LinearMap.smul_apply,smul_add,smul_smul,
    hθ,neg_smul,one_smul,smul_zero] at hh
  exact (sub_eq_zero.mp (show θ • coordinate F i s - coordinate F j s = 0 by
    rwa [sub_eq_add_neg])).symm

theorem rotation_source (hθ : θ * θ = -1) (hz : isotropic F i j θ s = 0) (hij : i ≠ j) :
    planeJ F i j (coordinate F i s) = (θ / 2) • coordinate F i s := by
  have h := planeJ_target F hij hθ s
  rw [isotropic_complement F hz,map_smul,smul_comm (θ/2)] at h
  exact (smul_right_injective X (by norm_num : (2:ℂ) ≠ 0)) h

theorem rotation_residual (i a : I) (s : X) :
    planeJ F i a (coordinate F a s) = (-(1/2):ℂ) • coordinate F i s := by
  unfold planeJ
  rw [LinearMap.neg_apply]
  exact (congrArg Neg.neg (LinearMap.congr_fun (rotation_coordinate F i a) s)).trans
    (neg_smul (1/2:ℂ) _).symm

variable (hθ : θ * θ = -1) (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j)
    (hp : Row F D E K θ q p) (he : Evaluation D E K θ L φ i j b x)
    (hz : isotropic F i j θ s = 0)
include hp he hi hj hθ hz

include hij in
theorem paired_value :
    φ (L i (p (coordinate F i s))) + φ (L j (p (coordinate F j s))) =
      (2*x+2*b-q-1/2) • φ (p (coordinate F i s)) := by
  rw [coordinate_pair hθ hz,map_smul,map_smul,map_smul,he.paired,hp.even,hp.odd i hi j hj hij,
    rotation_source hθ hz hij,map_smul,map_smul,map_smul,smul_smul,smul_smul]
  rw [show θ * (-θ*q) = q by rw [← mul_assoc,mul_neg,hθ,neg_neg,one_mul],
    show θ * (θ/2) = -(1/2) by rw [← mul_div_assoc,hθ,neg_div]]
  module

theorem residual_value (a : I) (ha : a ∈ D) (hai : a ≠ i) (haj : a ≠ j) :
    φ (L a (p (coordinate F a s))) = -φ (p (coordinate F i s)) := by
  rw [he.residual a ha hai haj,hp.odd i hi a ha hai.symm,hp.odd j hj a ha haj.symm,
    rotation_residual,rotation_residual,coordinate_pair hθ hz]
  simp only [map_smul,smul_comm (-(1/2):ℂ) θ]
  rw [smul_smul θ θ,hθ]
  module

#print axioms paired_value
#print axioms residual_value
end ClassicalFPP.SectionSeven.PlaneEnd
