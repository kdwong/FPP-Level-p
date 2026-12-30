import AlgebraicFPP.Symplectic.AlgebraicDecomposition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Restriction and projection to the first Lie algebra factor. -/

noncomputable section
open Representation WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3700

namespace ClassicalFPP.SectionFour.AlgebraicProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

open Representations
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation]
  (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [Q.Presentation]
  (X : Representations.{u} (productPairCoordinates P Q))

local notation "G" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "H" => WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ)
local notation "ε₁" => MonoidHom.id (G)
local notation "ε₂" => MonoidHom.id (H)
local notation "ε" => productPointHom A B (ε₁) (ε₂)

variable {P Q X}
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
  (U : Representations.{u} P) (W : Representations.{u} Q)
  (f : X.V →ₗ[ℂ] U.V ⊗[ℂ] W.V)
  (hf : X.Intertwines (productPairTensor P Q hC U W) f)

include hf in
theorem first_action (x : g) (v : X.V) :
    f (X.action (x,0) v) = (U.action x).rTensor W.V (f v) := by
  have ht (z : U.V ⊗[ℂ] W.V) :
      (productPairTensor P Q hC U W).action (x,0) z = (U.action x).rTensor W.V z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add a b ha hb => rw [map_add,ha,hb,map_add]
    | tmul a b =>
      rw [productPairTensor_action_tmul, LinearMap.rTensor_tmul]
      change U.action x a ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] W.action 0 b = _
      rw [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero]
  exact (hf.1 (x,0) v).trans (ht _)

include hf in
/-- Evaluation against a functional of the second factor gives
a nonzero map onto the first factor. -/
theorem first_projection (hi : U.IsIrreducible) (hw : W.IsIrreducible)
    (hs : Function.Surjective f) :
    ∃ a : X.V →ₗ[ℂ] U.V, a ≠ 0 ∧ ∀ x v, a (X.action (x,0) v) = U.action x (a v) := by
  letI : Nontrivial U.V := hi.1
  letI : Nontrivial W.V := hw.1
  obtain ⟨u,hu⟩ := exists_ne (0 : U.V)
  obtain ⟨w,hw'⟩ := exists_ne (0 : W.V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw'
  let p : U.V ⊗[ℂ] W.V →ₗ[ℂ] U.V :=
    (TensorProduct.rid ℂ U.V).toLinearMap.comp (φ.lTensor U.V)
  have hp (v : U.V) (t : W.V) : p (v ⊗ₜ[ℂ] t) = φ t • v := by
    simp [p]
  refine ⟨p.comp f,?_,?_⟩
  · obtain ⟨v,hv⟩ := hs (u ⊗ₜ[ℂ] w)
    intro hz
    have he : p (f v) = 0 := LinearMap.congr_fun hz v
    rw [hv,hp,hφ,one_smul] at he
    exact hu he
  · intro x v
    have ht (z : U.V ⊗[ℂ] W.V) :
        p ((U.action x).rTensor W.V z) = U.action x (p z) := by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero,map_zero,map_zero]
      | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
      | tmul a b => rw [LinearMap.rTensor_tmul,hp,hp,map_smul]
    exact (congrArg p (first_action hC U W f hf x v)).trans (ht _)

end ClassicalFPP.SectionFour.AlgebraicProduct
