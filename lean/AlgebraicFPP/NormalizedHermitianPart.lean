import SharedGK.Modules.Basic
import ClassicalFPP.PairHermitianFormDescent

/-! Hermitian part of a normalized invariant pairing. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open RationalComodule WithConv
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  {X : Representations.{0} P} {γ : PairConjugation P}

private def reversePairing {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ where
  toFun v :=
    { toFun := fun w ↦ conj (b w v)
      map_add' := fun x y ↦ by rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := fun c w ↦ by
        simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,map_mul,Complex.conj_conj,
          RingHom.id_apply] }
  map_add' x y := LinearMap.ext fun w ↦ by
    change conj (b w (x + y)) = conj (b w x) + conj (b w y)
    rw [map_add,map_add]
  map_smul' c v := LinearMap.ext fun w ↦ by
    change conj (b w (c • v)) = conj c • conj (b w v)
    rw [map_smul,smul_eq_mul,map_mul,smul_eq_mul]

/-- The Hermitian part preserves a real normalized diagonal coefficient. -/
theorem hermitian_of_pairing (γ : PairConjugation P) (X : Representations.{0} P)
    (b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)
    (hl : ∀ d x y, b (X.action d x) y = b x (-X.action (γ.lie d) y))
    (hk : ∀ k x y, b (atPoint (γ.coordinate.point k).ofConv X.coaction x)
      (atPoint k.ofConv X.coaction y) = b x y)
    (u : X.V) (hu : b u u = 1) :
    ∃ H : X.InvariantHermitianForm γ, H.toForm u u = 1 := by
  let a := (2 : ℂ)⁻¹ • (b + reversePairing b)
  have ha (x y) : a x y = (2 : ℂ)⁻¹ * (b x y + conj (b y x)) := rfl
  refine ⟨⟨a,⟨?_⟩,?_,?_⟩,?_⟩
  · intro x y
    change conj (a x y) = a y x
    rw [ha,ha,map_mul,map_inv₀,map_ofNat,map_add,Complex.conj_conj,add_comm]
  · intro d x y
    have h := hl (γ.lie d) y x
    rw [γ.involutive,map_neg] at h
    rw [ha,ha,hl,map_neg b,LinearMap.neg_apply,h,neg_neg]
  · intro k x y
    have h := hk (γ.coordinate.point k) y x
    rw [γ.coordinate.point_involutive] at h
    rw [ha,ha,hk,h]
  change a u u = 1
  rw [ha,hu,map_one]
  norm_num

end ABPTV

end ClassicalFPP
