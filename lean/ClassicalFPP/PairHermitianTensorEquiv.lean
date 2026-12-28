import ClassicalFPP.PairHermitianTensorTranspose

noncomputable section

set_option maxHeartbeats 400000

open CategoryTheory WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)

instance conjugateFunctor_additive : (conjugateFunctor γ hB).Additive where
  map_add := by
    intro A C a b
    apply hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := (ConjugateSpace.of A.V).surjective v
    change linearMap (conjugatePairMap γ hB (a + b)) (ConjugateSpace.of A.V v) =
      linearMap (conjugatePairMap γ hB a) (ConjugateSpace.of A.V v) +
        linearMap (conjugatePairMap γ hB b) (ConjugateSpace.of A.V v)
    rw [conjugatePairMap_apply γ hB (a + b) v, conjugatePairMap_apply γ hB a v,
      conjugatePairMap_apply γ hB b v]
    simp only [linearMap_add, LinearMap.add_apply, map_add] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Double conjugation is canonically the identity on algebraic joint modules. -/
def conjugatePairDoubleIso (K : Representations.{u} P) :
    K ≅ conjugateModule (conjugateModule K γ hB) γ hB := by
  let c₁ := ConjugateSpace.of K.V
  let c₂ := ConjugateSpace.of (ConjugateSpace K.V)
  let e : K.V ≃ₗ[ℂ] ConjugateSpace (ConjugateSpace K.V) :=
    { toFun := fun k ↦ c₂ (c₁ k)
      invFun := fun k ↦ c₁.symm (c₂.symm k)
      left_inv := fun k ↦ by
        change c₁.symm (c₂.symm (c₂ (c₁ k))) = k
        rw [c₂.symm_apply_apply, c₁.symm_apply_apply]
      right_inv := fun k ↦ by
        change c₂ (c₁ (c₁.symm (c₂.symm k))) = k
        rw [c₁.apply_symm_apply, c₂.apply_symm_apply]
      map_add' := fun k k' ↦ by simp only [map_add]
      map_smul' := fun c k ↦ by simp only [map_smulₛₗ, Complex.conj_conj, RingHom.id_apply] }
  refine isoOfBijective (ofMap e.toLinearMap ⟨?_, ?_⟩) e.bijective
  · intro z k
    change c₂ (c₁ (K.action z k)) =
      (conjugateModule (conjugateModule K γ hB) γ hB).action z (c₂ (c₁ k))
    erw [conjugateModule_action_apply γ hB (conjugateModule K γ hB),
      conjugateModule_action_apply γ hB K, γ.involutive z] <;> rfl
  · symm
    apply colinear_of_algebraicPoints hB
    intro p k
    let q : WithConv (B →ₐ[ℂ] ℂ) := toConv p
    change c₂ (c₁ (atPoint p K.coaction k)) =
      atPoint p (conjugateModule (conjugateModule K γ hB) γ hB).coaction (c₂ (c₁ k))
    have ha (Y : Representations.{u} P) (r : WithConv (B →ₐ[ℂ] ℂ)) (y : Y.V) :
        atPoint r.ofConv (conjugateModule Y γ hB).coaction (ConjugateSpace.of Y.V y) =
          ConjugateSpace.of Y.V (atPoint (γ.coordinate.point r).ofConv Y.coaction y) := by
      rw [conjugateModule_coaction]
      exact conjugateCoaction_atPoint γ.coordinate Y.coaction hB r y
    have e₁ := ha K (γ.coordinate.point q) k
    rw [γ.coordinate.point_involutive] at e₁
    exact ((ha (conjugateModule K γ hB) q (c₁ k)).trans (congrArg c₂ e₁)).symm

theorem conjugatePairDoubleIso_hom_apply (K : Representations.{u} P) (k : K.V) :
    linearMap (conjugatePairDoubleIso γ hB K).hom k =
      ConjugateSpace.of (ConjugateSpace K.V) (ConjugateSpace.of K.V k) := rfl

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (K T X : Representations.{u} P)
local notation "Kb" => conjugateModule K γ hB
local notation "eK" => ConjugateSpace.of K.V
local notation "eKb" => ConjugateSpace.of (ConjugateSpace K.V)
local notation "DX" => restrictedHermitianDual X γ hB hP
local notation "DT" => restrictedHermitianDual T γ hB hP
local notation "evX" => restrictedHermitianEvaluation X γ hB hP
local notation "evT" => restrictedHermitianEvaluation T γ hB hP
local notation "tr" => tensorHermitianTranspose γ hB hP K T X

set_option backward.isDefEq.respectTransparency false in
theorem tensorHermitianTranspose_add (f a : tensorProduct K T hB ⟶ DX) :
    tr (f + a) = tr f + tr a := by
  apply hom_ext
  apply TensorProduct.ext'
  intro k x
  obtain ⟨k, rfl⟩ := (eK).surjective k
  apply restrictedHermitianEvaluation_injective T γ hB hP
  apply LinearMap.ext
  intro t
  simp only [linearMap_add, LinearMap.add_apply, map_add]
  erw [tensorHermitianTranspose_evaluation γ hB hP K T X (f + a) k x t,
    tensorHermitianTranspose_evaluation γ hB hP K T X f k x t,
    tensorHermitianTranspose_evaluation γ hB hP K T X a k x t]
  simp only [linearMap_add, LinearMap.add_apply, map_add] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem tensorHermitianTranspose_smul (c : ℂ) (f : tensorProduct K T hB ⟶ DX) :
    tr (c • f) = conj c • tr f := by
  apply hom_ext
  apply TensorProduct.ext'
  intro k x
  obtain ⟨k, rfl⟩ := (eK).surjective k
  apply restrictedHermitianEvaluation_injective T γ hB hP
  apply LinearMap.ext
  intro t
  simp only [linearMap_smul, LinearMap.smul_apply, map_smul]
  erw [tensorHermitianTranspose_evaluation γ hB hP K T X (c • f) k x t,
    tensorHermitianTranspose_evaluation γ hB hP K T X f k x t]
  simp only [linearMap_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, map_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Tensor Hermitian transposition commutes with precomposition in the tensor factor. -/
theorem tensorHermitianTranspose_precompose {K' : Representations.{u} P} (a : K' ⟶ K)
    (f : tensorProduct K T hB ⟶ DX) :
    tensorHermitianTranspose γ hB hP K' T X ((tensorRight T hB).map a ≫ f) =
      (tensorRight X hB).map (conjugatePairMap γ hB a) ≫ tr f := by
  apply hom_ext
  apply TensorProduct.ext'
  intro k x
  obtain ⟨k, rfl⟩ := (ConjugateSpace.of K'.V).surjective k
  apply restrictedHermitianEvaluation_injective T γ hB hP
  apply LinearMap.ext
  intro t
  have ha : linearMap ((tensorRight X hB).map (conjugatePairMap γ hB a))
        (ConjugateSpace.of K'.V k ⊗ₜ[ℂ] x) = eK (linearMap a k) ⊗ₜ[ℂ] x := by
    change (linearMap (conjugatePairMap γ hB a)).rTensor X.V _ = _
    rw [LinearMap.rTensor_tmul, conjugatePairMap_apply]
  have hb := tensorHermitianTranspose_evaluation γ hB hP K' T X
    ((tensorRight T hB).map a ≫ f) k x t
  have hc := tensorHermitianTranspose_evaluation γ hB hP K T X f (linearMap a k) x t
  refine hb.trans ((Eq.trans ?_ hc.symm).trans
    (congrArg (fun w ↦ evT (linearMap (tr f) w) t) ha.symm))
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The full tensor Hermitian transpose is an additive equivalence, without
finite-dimensional hypotheses on any of the three joint modules. -/
def tensorHermitianTransposeAddEquiv :
    (tensorProduct K T hB ⟶ DX) ≃+ (tensorProduct (Kb) X hB ⟶ DT) where
  toFun := tr
  invFun a := (tensorRight T hB).map (conjugatePairDoubleIso γ hB K).hom ≫
    tensorHermitianTranspose γ hB hP (Kb) X T a
  left_inv f := by
    apply hom_ext
    apply TensorProduct.ext'
    intro k t
    apply restrictedHermitianEvaluation_injective X γ hB hP
    apply LinearMap.ext
    intro x
    change evX (linearMap (tensorHermitianTranspose γ hB hP (Kb) X T (tr f))
      (eKb (eK k) ⊗ₜ[ℂ] t)) x = evX (linearMap f (k ⊗ₜ[ℂ] t)) x
    erw [tensorHermitianTranspose_evaluation, tensorHermitianTranspose_evaluation, Complex.conj_conj]
  right_inv a := by
    apply hom_ext
    apply TensorProduct.ext'
    intro k x
    obtain ⟨k, rfl⟩ := (eK).surjective k
    apply restrictedHermitianEvaluation_injective T γ hB hP
    apply LinearMap.ext
    intro t
    erw [tensorHermitianTranspose_evaluation]
    change conj (evX (linearMap (tensorHermitianTranspose γ hB hP (Kb) X T a)
      (eKb (eK k) ⊗ₜ[ℂ] t)) x) = evT (linearMap a (eK k ⊗ₜ[ℂ] x)) t
    erw [tensorHermitianTranspose_evaluation, Complex.conj_conj]
  map_add' := tensorHermitianTranspose_add γ hB hP K T X

end ClassicalFPP.Representations
