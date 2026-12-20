import ClassicalFPP.HermitianTransposeCochains
import ClassicalFPP.PairTensor
import Mathlib.Tactic.LinearCombination

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.PairModule

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair B g} (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (K T X : PairModule.{u} P)

local notation "Kb" => conjugateModule K γ hB
local notation "eK" => ConjugateSpace.of K.V
local notation "KT" => tensorProduct K T hB
local notation "S" => tensorProduct (Kb) X hB
local notation "DX" => restrictedHermitianDual X γ hB hP
local notation "DT" => restrictedHermitianDual T γ hB hP
local notation "evX" => restrictedHermitianEvaluation X γ hB hP
local notation "evT" => restrictedHermitianEvaluation T γ hB hP

variable (f : tensorProduct K T hB ⟶ restrictedHermitianDual X γ hB hP)

set_option backward.isDefEq.respectTransparency false in
private def fullTensorHermitianTranspose : (S).V →ₗ[ℂ] FullHermitianDual T.V :=
  TensorProduct.lift
    { toFun := fun k ↦
        { toFun := fun x ↦
            { toFun := fun t ↦ conj (evX (linearMap f ((eK).symm k ⊗ₜ[ℂ] t)) x)
              map_add' := by
                intro t t'
                simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
              map_smul' := by
                intro c t
                simp only [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply,
                  smul_eq_mul, map_mul] }
          map_add' := by
            intro x x'
            ext t
            change conj (evX (linearMap f ((eK).symm k ⊗ₜ[ℂ] t)) (x + x')) =
              conj (evX (linearMap f ((eK).symm k ⊗ₜ[ℂ] t)) x) +
                conj (evX (linearMap f ((eK).symm k ⊗ₜ[ℂ] t)) x')
            simp only [map_add]
          map_smul' := by
            intro c x
            ext t
            change conj (evX (linearMap f ((eK).symm k ⊗ₜ[ℂ] t)) (c • x)) =
              c • conj (evX (linearMap f ((eK).symm k ⊗ₜ[ℂ] t)) x)
            simp only [map_smulₛₗ, smul_eq_mul, map_mul, Complex.conj_conj] }
      map_add' := by
        intro k k'
        ext x t
        change conj (evX (linearMap f ((eK).symm (k + k') ⊗ₜ[ℂ] t)) x) =
          conj (evX (linearMap f ((eK).symm k ⊗ₜ[ℂ] t)) x) +
            conj (evX (linearMap f ((eK).symm k' ⊗ₜ[ℂ] t)) x)
        simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply]
      map_smul' := by
        intro c k
        ext x t
        change conj (evX (linearMap f ((eK).symm (c • k) ⊗ₜ[ℂ] t)) x) =
          c • conj (evX (linearMap f ((eK).symm k ⊗ₜ[ℂ] t)) x)
        simp only [map_smulₛₗ, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply,
          smul_eq_mul, map_mul, Complex.conj_conj, RingHom.id_apply] }

private theorem fullTensorHermitianTranspose_tmul (k : K.V) (x : X.V) (t : T.V) :
    fullTensorHermitianTranspose γ hB hP K T X f (eK k ⊗ₜ[ℂ] x) t =
      conj (evX (linearMap f (k ⊗ₜ[ℂ] t)) x) := by
  change conj (evX (linearMap f ((eK).symm (eK k) ⊗ₜ[ℂ] t)) x) = _
  rw [(eK).symm_apply_apply]

private theorem tensorPoint (A C : PairModule.{u} P) (p : B →ₐ[ℂ] ℂ) (a : A.V) (c : C.V) :
    atPoint p (tensorProduct A C hB).coaction (a ⊗ₜ[ℂ] c) =
      atPoint p A.coaction a ⊗ₜ[ℂ] atPoint p C.coaction c :=
  atPoint_tensor p A.coaction C.coaction a c

set_option backward.isDefEq.respectTransparency false in
private theorem fullTensorHermitianTranspose_atPoint (p : WithConv (B →ₐ[ℂ] ℂ))
    (w : (S).V) (t : T.V) :
    fullTensorHermitianTranspose γ hB hP K T X f (atPoint p.ofConv (S).coaction w) t =
      fullTensorHermitianTranspose γ hB hP K T X f w
        (atPoint (γ.coordinate.point p⁻¹).ofConv T.coaction t) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
  | tmul k x =>
    obtain ⟨k, rfl⟩ := (eK).surjective k
    rw [tensorPoint hB, conjugateCoaction_atPoint γ.coordinate K.coaction hB p]
    rw [fullTensorHermitianTranspose_tmul, fullTensorHermitianTranspose_tmul]
    apply congrArg conj
    let q := γ.coordinate.point p
    have hq : γ.coordinate.point q⁻¹ = p⁻¹ := by
      dsimp only [q]
      rw [γ.coordinate.point_inv, γ.coordinate.point_involutive]
    have he := atPoint_natural q.ofConv (linearMap f) (morphism_intertwines f).2.symm
      (k ⊗ₜ[ℂ] atPoint q⁻¹.ofConv T.coaction t)
    rw [tensorPoint hB, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at he
    rw [γ.coordinate.point_inv]
    change evX (linearMap f (atPoint q.ofConv K.coaction k ⊗ₜ[ℂ] t))
        (atPoint p.ofConv X.coaction x) =
      evX (linearMap f (k ⊗ₜ[ℂ] atPoint q⁻¹.ofConv T.coaction t)) x
    rw [← he, restrictedHermitianDual_atPoint, hq, ← atPoint_convMul,
      inv_mul_cancel, atPoint_convOne]

private def tensorHermitianLift :
    letI := (S).coaction
    letI := (DT).coaction
    TauCeti.Comodule.Hom ℂ B (S).V (DT).V :=
  restrictedHermitianLift T γ hB (S).coaction hP
    (fullTensorHermitianTranspose γ hB hP K T X f)
    (fullTensorHermitianTranspose_atPoint γ hB hP K T X f)

private theorem tensorHermitianLift_evaluation (k : K.V) (x : X.V) (t : T.V) :
    evT (tensorHermitianLift γ hB hP K T X f (eK k ⊗ₜ[ℂ] x)) t =
      conj (evX (linearMap f (k ⊗ₜ[ℂ] t)) x) :=
  (restrictedHermitianLift_evaluation T γ hB (S).coaction hP _ _ _ t).trans
    (fullTensorHermitianTranspose_tmul γ hB hP K T X f k x t)

private theorem tensorHermitian_lie (z : g) (k : K.V) (x : X.V) (t : T.V) :
    conj (evX (linearMap f (K.action (γ.lie z) k ⊗ₜ[ℂ] t)) x) +
        conj (evX (linearMap f (k ⊗ₜ[ℂ] t)) (X.action z x)) =
      -conj (evX (linearMap f (k ⊗ₜ[ℂ] T.action (γ.lie z) t)) x) := by
  have h := (morphism_intertwines f).1 (γ.lie z) (k ⊗ₜ[ℂ] t)
  change linearMap f ((KT).action (γ.lie z) (k ⊗ₜ[ℂ] t)) =
    (DX).action (γ.lie z) (linearMap f (k ⊗ₜ[ℂ] t)) at h
  rw [tensorProduct_action_tmul K T hB] at h
  have he := congrArg (fun v : (DX).V ↦ conj (evX v x)) h
  simp only [map_add, LinearMap.add_apply, restrictedHermitianDual_action_apply, map_neg] at he
  rw [γ.involutive z] at he
  linear_combination he

set_option backward.isDefEq.respectTransparency false in
/-- Hermitian transposition exchanges the two coefficient factors, conjugating
the remaining tensor factor. All three algebraic pair modules may be infinite-dimensional. -/
def tensorHermitianTranspose : tensorProduct (conjugateModule K γ hB) X hB ⟶ DT := by
  letI := (S).coaction
  letI := (DT).coaction
  let F := tensorHermitianLift γ hB hP K T X f
  refine ofMap F.toLinearMap ⟨?_, F.map_coact.symm⟩
  intro z w
  have hl : F.toLinearMap.comp ((S).action z) = ((DT).action z).comp F.toLinearMap := by
    apply TensorProduct.ext'
    intro k x
    obtain ⟨k, rfl⟩ := (eK).surjective k
    apply restrictedHermitianEvaluation_injective T γ hB hP
    apply LinearMap.ext
    intro t
    change evT (F.toLinearMap ((S).action z (eK k ⊗ₜ[ℂ] x))) t =
      evT ((DT).action z (F.toLinearMap (eK k ⊗ₜ[ℂ] x))) t
    rw [tensorProduct_action_tmul (Kb) X hB, conjugateModule_action_apply γ hB K]
    have hF (k' : K.V) (x' : X.V) (t' : T.V) :
        evT (F.toLinearMap (eK k' ⊗ₜ[ℂ] x')) t' = conj (evX (linearMap f (k' ⊗ₜ[ℂ] t')) x') :=
      tensorHermitianLift_evaluation γ hB hP K T X f k' x' t'
    simp only [map_add, LinearMap.add_apply, restrictedHermitianDual_action_apply, hF]
    exact tensorHermitian_lie γ hB hP K T X f z k x t
  exact LinearMap.congr_fun hl w

/-- The tensor transpose has the full trilinear evaluation, with no chosen forms. -/
theorem tensorHermitianTranspose_evaluation (k : K.V) (x : X.V) (t : T.V) :
    evT (linearMap (tensorHermitianTranspose γ hB hP K T X f) (eK k ⊗ₜ[ℂ] x)) t =
      conj (evX (linearMap f (k ⊗ₜ[ℂ] t)) x) :=
  tensorHermitianLift_evaluation γ hB hP K T X f k x t

end ClassicalFPP.PairModule
