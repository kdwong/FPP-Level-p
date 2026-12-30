import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryDiscretePlaneTensor
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints
import ClassicalFPP.SectionFourPlaneDiscreteSeriesHermitian
import ClassicalFPP.SectionFourPlaneInverseTranspose
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductUnitarity
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! The positive form on the prescribed ordinary tensor coefficient. -/

noncomputable section

open Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct PiTensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization

open SectionFour.RealPlane

attribute [local instance] LieRing.ofAssociativeRing

variable {B g I : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [Fintype I] [DecidableEq I]
  {P : GKCoordinates B g} [P.Presentation] {X : Representations P} {k : I → ℕ}
  {plane : I → g →ₗ⁅ℂ⁆ planeLie}
  {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {chi : GroupLike ℂ B}
  (R : DiscretePlaneTensorRealization X k plane compact chi)

local notation "M" => ⨂[ℂ] _i : I, planeDiscreteCarrier
local notation "tensor" => PiTensorProduct.tprod ℂ (s := fun _ : I ↦ planeDiscreteCarrier)
local notation "v[" u "]" => (fun i ↦ planeDiscreteBasis ((u : I → Bool × ℕ) i).1 (u i).2)

/-- The tensor product of the earlier plane modules maps to the actual
inducing coefficient by its prescribed basis. -/
def tensorEquiv : (M) ≃ₗ[ℂ] X.V :=
  (Basis.piTensorProduct (fun _ : I ↦ Finsupp.basisSingleOne)).equiv R.basis (Equiv.refl _)

theorem tensorEquiv_basis (u : I → Bool × ℕ) :
    R.tensorEquiv (tensor v[u]) = R.basis u := by
  have h : (Basis.piTensorProduct (fun _ : I ↦
      (Finsupp.basisSingleOne : Basis (Bool × ℕ) ℂ planeDiscreteCarrier))) u =
      tensor v[u] := by rw [Basis.piTensorProduct_apply]; rfl
  rw [← h]
  exact Basis.equiv_apply _ _ _ _

/-- The actual Lie action on each tensor basis vector is the sum of the
individual plane actions, transported by the prescribed basis isomorphism. -/
theorem action_basis_as_tensor (a : g) (u : I → Bool × ℕ) :
    X.action a (R.basis u) = ∑ i, R.tensorEquiv
      (tensor (Function.update v[u] i (planeDiscreteLieAction (k i) (plane i a) (v[u] i)))) := by
  rw [R.lie]
  apply Finset.sum_congr rfl
  intro i _
  let f := (tensor).toLinearMap v[u] i
  have hf : Finsupp.linearCombination ℂ (fun p ↦ R.basis (Function.update u i p)) =
      R.tensorEquiv.toLinearMap.comp f := by
    apply Finsupp.lhom_ext
    intro p c
    rw [← Finsupp.smul_single_one p c, map_smul, map_smul]
    congr 1
    rw [Finsupp.linearCombination_single, one_smul, LinearMap.comp_apply]
    change R.basis (Function.update u i p) =
      R.tensorEquiv (tensor (Function.update v[u] i (planeDiscreteBasis p.1 p.2)))
    rw [← R.tensorEquiv_basis (Function.update u i p)]
    congr 2
    funext l
    by_cases hl : l = i
    · subst l; simp
    · simp [Function.update_of_ne hl]
  rw [hf]
  rfl

/-- At a compact point the action on the prescribed basis is the tensor of
the plane actions multiplied by the actual value of the sign character. -/
theorem compact_basis_as_tensor (hk : ∀ i, 0 < k i) (p : B →ₐ[ℂ] ℂ)
    (u : I → Bool × ℕ) :
    atPoint p X.coaction (R.basis u) = p (chi : B) • R.tensorEquiv
      (tensor (fun i ↦ atPoint (p.comp (compact i).toAlgHom)
        (planeDiscreteRationalCompact (k i) (hk i)) (v[u] i))) := by
  change LinearMap.tensorComponent p.toLinearMap (X.coact (R.basis u)) = _
  rw [R.coaction]
  have he : (fun i ↦ atPoint (p.comp (compact i).toAlgHom)
      (planeDiscreteRationalCompact (k i) (hk i)) (v[u] i)) =
      (fun i ↦ ∑ t : Bool, p (compact i (planeOrthogonalPowerCoefficient
        (k i + 2 * (u i).2) t (u i).1)) • planeDiscreteBasis t (u i).2) :=
    funext fun i ↦ planeDiscreteRationalCompact_atPoint_basis
      (k i) (hk i) (p.comp (compact i).toAlgHom) (u i).1 (u i).2
  rw [he, MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, map_sum, map_smul, Finset.smul_sum, smul_smul,
    LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_mul, map_prod]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (_ • ·) (R.tensorEquiv_basis (fun i ↦ (t i, (u i).2))).symm

include R

/-- Inverse transpose on the planes in a specified set is implemented
by the product of the signs on their string indices.
The compact coaction changes the string orientations and preserves
their indices, so the same map is equivariant for the full compact
group, including the twisting character. -/
theorem exists_cartanEquiv_on (E : Finset I) (θ : g →ₗ⁅ℂ⁆ g)
    (hθ : ∀ i a, plane i (θ a) =
      if i ∈ E then planeInverseTransposeLieEquiv (plane i a) else plane i a) :
    ∃ U : X.V ≃ₗ[ℂ] X.V,
      (∀ a z, U (X.action a z) = X.action (θ a) (U z)) ∧
      U.toLinearMap.rTensor B ∘ₗ X.coact = X.coact ∘ₗ U.toLinearMap := by
  classical
  let s (u : I → Bool × ℕ) : ℂ := ∏ i ∈ E, (-1 : ℂ) ^ (u i).2
  let T : X.V →ₗ[ℂ] X.V := R.basis.constr ℂ (fun u ↦ s u • R.basis u)
  have hT (u : I → Bool × ℕ) : T (R.basis u) = s u • R.basis u := R.basis.constr_basis ℂ _ u
  have hStep (u : I → Bool × ℕ) (i : I) (hi : i ∈ E) (b : Bool) (n : ℕ) :
      s (Function.update u i (b, n + 1)) = -s (Function.update u i (b, n)) := by
    let f : I → ℂ := fun j ↦ (-1 : ℂ) ^ (u j).2
    have h (n : ℕ) : (fun j ↦ (-1 : ℂ) ^ (Function.update u i (b, n) j).2) =
        Function.update f i ((-1 : ℂ) ^ n) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [f, Function.update_of_ne h]
    simp only [s, h, Finset.prod_update_of_mem hi, pow_succ]
    ring
  have hUp (u : I → Bool × ℕ) (i : I) (hi : i ∈ E) (b : Bool) (n : ℕ) (hu : u i = (b, n)) :
      s (Function.update u i (b, n + 1)) = -s u := by
    rw [hStep u i hi b n, ← hu, Function.update_eq_self]
  have hDown (u : I → Bool × ℕ) (i : I) (hi : i ∈ E) (b : Bool) (n : ℕ) (hu : u i = (b, n + 1)) :
      s (Function.update u i (b, n)) = -s u := by
    have h := hStep u i hi b n
    rw [← hu, Function.update_eq_self] at h
    exact neg_injective (by simpa only [neg_neg] using h.symm)
  let place (u : I → Bool × ℕ) (i : I) : planeDiscreteCarrier →ₗ[ℂ] X.V :=
    Finsupp.linearCombination ℂ (fun w ↦ R.basis (Function.update u i w))
  have hp (u : I → Bool × ℕ) (i : I) (b : Bool) (n : ℕ) :
      place u i (planeDiscreteBasis b n) = R.basis (Function.update u i (b, n)) := by
    simp [place, planeDiscreteBasis]
  have hLocal (u : I → Bool × ℕ) (i : I) (hi : i ∈ E) (A : planeLie) :
      T (place u i (planeDiscreteLieAction (k i) A (v[u] i))) =
        s u • place u i (planeDiscreteLieAction (k i) (planeInverseTransposeLieEquiv A) (v[u] i)) := by
    let l : planeLie →ₗ[ℂ] X.V := (place u i).comp ((planeDiscreteLieAction (k i)).toLinearMap.flip (v[u] i))
    have he : T.comp l = s u • (l.comp planeInverseTransposeLieEquiv.toLinearEquiv.toLinearMap) := by
      apply (TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans).ext
      intro j
      fin_cases j
      · change (T.comp l) ((TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans) (0 : Fin 3)) =
          (s u • (l.comp planeInverseTransposeLieEquiv.toLinearEquiv.toLinearMap))
            ((TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans) (0 : Fin 3))
        rw [TauCeti.basisOfIsSl2Triple_zero (K := ℂ) plane_sl2 plane_sl2_spans]
        change T (place u i (planeDiscreteLieAction (k i) planeE (v[u] i))) =
          s u • place u i (planeDiscreteLieAction (k i) (planeInverseTransposeLieEquiv planeE) (v[u] i))
        rw [planeInverseTransposeLieEquiv_E, map_neg, LinearMap.neg_apply, map_neg, planeDiscreteLieAction_E]
        by_cases hb : (u i).1 = true
        · let n := (u i).2
          have hu : u i = (true, n) := Prod.ext hb rfl
          simp only [hu, planeDiscreteE_positive,smul_neg]
          rw [hp u i true (n+1), hT, hUp u i hi true n hu, neg_smul]
        · have hfalse : (u i).1 = false := by cases h : (u i).1 <;> simp_all
          cases hn : (u i).2 with
          | zero =>
            have hu : u i = (false, 0) := Prod.ext hfalse hn
            simp only [hu,planeDiscreteE_negative_zero,planeDiscreteF_positive_zero]
            rw [map_zero (place u i), map_zero, neg_zero, smul_zero]
          | succ m =>
            have hu : u i = (false, m + 1) := Prod.ext hfalse hn
            simp only [hu,planeDiscreteE_negative_succ,smul_neg]
            rw [map_smul (place u i), hp u i false m, map_smul T, hT, hDown u i hi false m hu]
            module
      · change (T.comp l) ((TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans) (1 : Fin 3)) =
          (s u • (l.comp planeInverseTransposeLieEquiv.toLinearEquiv.toLinearMap))
            ((TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans) (1 : Fin 3))
        rw [TauCeti.basisOfIsSl2Triple_one (K := ℂ) plane_sl2 plane_sl2_spans]
        change T (place u i (planeDiscreteLieAction (k i) planeF (v[u] i))) =
          s u • place u i (planeDiscreteLieAction (k i) (planeInverseTransposeLieEquiv planeF) (v[u] i))
        rw [planeInverseTransposeLieEquiv_F, map_neg, LinearMap.neg_apply, map_neg, planeDiscreteLieAction_F]
        by_cases hb : (u i).1 = false
        · let n := (u i).2
          have hu : u i = (false, n) := Prod.ext hb rfl
          simp only [hu, planeDiscreteF_negative,smul_neg]
          rw [hp u i false (n+1), hT, hUp u i hi false n hu, neg_smul]
        · have htrue : (u i).1 = true := by cases h : (u i).1 <;> simp_all
          cases hn : (u i).2 with
          | zero =>
            have hu : u i = (true, 0) := Prod.ext htrue hn
            simp only [hu,planeDiscreteE_negative_zero,planeDiscreteF_positive_zero]
            rw [map_zero (place u i), map_zero, neg_zero, smul_zero]
          | succ m =>
            have hu : u i = (true, m + 1) := Prod.ext htrue hn
            simp only [hu,planeDiscreteF_positive_succ,smul_neg]
            rw [map_smul (place u i), hp u i true m, map_smul T, hT, hDown u i hi true m hu]
            module
      · change (T.comp l) ((TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans) (2 : Fin 3)) =
          (s u • (l.comp planeInverseTransposeLieEquiv.toLinearEquiv.toLinearMap))
            ((TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans) (2 : Fin 3))
        rw [TauCeti.basisOfIsSl2Triple_two (K := ℂ) plane_sl2 plane_sl2_spans]
        change T (place u i (planeDiscreteLieAction (k i) planeH (v[u] i))) =
          s u • place u i (planeDiscreteLieAction (k i) (planeInverseTransposeLieEquiv planeH) (v[u] i))
        rw [planeInverseTransposeLieEquiv_H, planeDiscreteLieAction_H, planeDiscreteH_basis,
          map_smul, hp, Prod.eta, Function.update_eq_self, map_smul, hT, smul_comm]
    exact LinearMap.congr_fun he A
  have hInv : T.comp T = LinearMap.id := by
    apply R.basis.ext
    intro u
    simp only [LinearMap.comp_apply, hT, map_smul, smul_smul, LinearMap.id_apply]
    have h : s u * s u = 1 := by
      dsimp only [s]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [h, one_smul]
  have hLie (a : g) : T.comp (X.action a) = (X.action (θ a)).comp T := by
    apply R.basis.ext
    intro u
    simp only [LinearMap.comp_apply, hT, R.lie, map_sum, map_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hθ]
    by_cases hi : i ∈ E
    · rw [if_pos hi]
      exact hLocal u i hi (plane i a)
    · rw [if_neg hi]
      have hplace : T.comp (place u i) = s u • place u i := by
        apply Finsupp.lhom_ext
        intro w c
        rw [LinearMap.comp_apply, LinearMap.smul_apply]
        have hB : place u i (Finsupp.single w c) = c • R.basis (Function.update u i w) := by
          simp [place]
        have hweight : s (Function.update u i w) = s u := by
          apply Finset.prod_congr rfl
          intro j hj
          have hji : j ≠ i := by
            intro hji
            exact hi (hji ▸ hj)
          rw [Function.update_of_ne hji]
        rw [hB, map_smul, hT, hweight, smul_comm c (s u)]
      exact LinearMap.congr_fun hplace _
  have hCompact : T.rTensor B ∘ₗ X.coact = X.coact ∘ₗ T := by
    apply R.basis.ext
    intro u
    simp only [LinearMap.comp_apply, hT, map_sum, map_smul, R.coaction,
      Finset.smul_sum, LinearMap.rTensor_tmul]
    apply Finset.sum_congr rfl
    intro t _
    have hs : s (fun i ↦ (t i, (u i).2)) = s u := rfl
    rw [hs]
    rfl
  let U : X.V ≃ₗ[ℂ] X.V :=
    { T with
      invFun := T
      left_inv := fun z ↦ LinearMap.congr_fun hInv z
      right_inv := fun z ↦ LinearMap.congr_fun hInv z }
  exact ⟨U, fun a z ↦ LinearMap.congr_fun (hLie a) z, hCompact⟩

/-- The simultaneous inverse transpose on all planes is the
specialization to the full index set. -/
theorem exists_cartanEquiv (θ : g →ₗ⁅ℂ⁆ g)
    (hθ : ∀ i a, plane i (θ a) = planeInverseTransposeLieEquiv (plane i a)) :
    ∃ U : X.V ≃ₗ[ℂ] X.V,
      (∀ a z, U (X.action a z) = X.action (θ a) (U z)) ∧
      U.toLinearMap.rTensor B ∘ₗ X.coact = X.coact ∘ₗ U.toLinearMap := by
  classical
  apply R.exists_cartanEquiv_on Finset.univ θ
  simpa using hθ

/-- The positive Hermitian form on the prescribed coefficient is
invariant at compact points where the plane actions preserve their
forms and the twisting character has absolute value one. It is
skew-invariant for every tangent acting skew-adjointly on each plane. -/
theorem exists_positiveForm_of_plane_forms (hk : ∀ i, 0 < k i) :
    ∃ b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ,
      b.IsSymm ∧ (∀ x ≠ 0, 0 < (b x x).re) ∧
      (∀ u w, b (R.basis u) (R.basis w) =
        ∏ i, planeDiscretePairing (k i) (v[u] i) (v[w] i)) ∧
      (∀ p : B →ₐ[ℂ] ℂ,
        conj (p (chi : B)) * p (chi : B) = 1 →
        (∀ i v w, planeDiscretePairing (k i)
            (atPoint (p.comp (compact i).toAlgHom) (planeDiscreteRationalCompact (k i) (hk i)) v)
            (atPoint (p.comp (compact i).toAlgHom) (planeDiscreteRationalCompact (k i) (hk i)) w) =
          planeDiscretePairing (k i) v w) →
        ∀ x y, b (atPoint p X.coaction x) (atPoint p X.coaction y) = b x y) ∧
      ∀ a : g,
        (∀ i v w, planeDiscretePairing (k i)
            (planeDiscreteLieAction (k i) (plane i a) v) w +
          planeDiscretePairing (k i) v (planeDiscreteLieAction (k i) (plane i a) w) = 0) →
        ∀ x y, b (X.action a x) y + b x (X.action a y) = 0 := by
  obtain ⟨C, hC⟩ := exists_piTensorProductInnerProductCore
    (fun i ↦ planeDiscreteInnerCore (k i) (hk i))
  let e := R.tensorEquiv
  let F := pullbackInnerProduct C e.symm.toLinearMap e.symm.injective
  let : NormedAddCommGroup X.V := F.toNormedAddCommGroup
  let : InnerProductSpace ℂ X.V := InnerProductSpace.ofCore F.toCore
  let b := innerₛₗ ℂ (E := X.V)
  have hprod (v w : I → planeDiscreteCarrier) : b (e (tensor v)) (e (tensor w)) =
      ∏ i, planeDiscretePairing (k i) (v i) (w i) := by
    change C.inner (e.symm (e (tensor v))) (e.symm (e (tensor w))) = _
    rw [e.symm_apply_apply, e.symm_apply_apply, hC]
    rfl
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun x y ↦ F.conj_inner_symm y x⟩
  · intro x hx
    exact (re_inner_self_pos (𝕜 := ℂ)).2 hx
  · intro u w
    rw [← R.tensorEquiv_basis u, ← R.tensorEquiv_basis w]
    exact hprod v[u] v[w]
  · intro p hχ hp
    let A := atPoint p X.coaction
    have hb (u w : I → Bool × ℕ) : b (A (R.basis u)) (A (R.basis w)) =
        b (R.basis u) (R.basis w) := by
      change b (atPoint p X.coaction (R.basis u)) (atPoint p X.coaction (R.basis w)) = _
      rw [R.compact_basis_as_tensor hk, R.compact_basis_as_tensor hk,
        ← R.tensorEquiv_basis u, ← R.tensorEquiv_basis w]
      have hχ' : p (chi : B) * conj (p (chi : B)) = 1 := by rw [mul_comm, hχ]
      simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
        ← mul_assoc, hχ', one_mul]
      change b (e (tensor _)) (e (tensor _)) = b (e (tensor _)) (e (tensor _))
      simp only [hprod, hp]
    have hrow (u : I → Bool × ℕ) : (b (A (R.basis u))).comp A = b (R.basis u) := by
      apply R.basis.ext
      intro w
      exact hb u w
    intro x y
    have hy : (b.flip (A y)).comp A = b.flip y := by
      apply R.basis.ext
      intro u
      exact LinearMap.congr_fun (hrow u) y
    exact LinearMap.congr_fun hy x
  · intro a ha
    let A := X.action a
    have hb (u w : I → Bool × ℕ) : b (A (R.basis u)) (R.basis w) +
        b (R.basis u) (A (R.basis w)) = 0 := by
      change b (X.action a (R.basis u)) (R.basis w) +
        b (R.basis u) (X.action a (R.basis w)) = 0
      rw [R.action_basis_as_tensor, R.action_basis_as_tensor,
        ← R.tensorEquiv_basis u, ← R.tensorEquiv_basis w]
      simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      change b (e (tensor _)) (e (tensor _)) + b (e (tensor _)) (e (tensor _)) = 0
      rw [hprod, hprod]
      have hi := Finset.mem_univ i
      let t (l : I) := planeDiscretePairing (k l) (v[u] l) (v[w] l)
      have hl : (∏ l ∈ Finset.univ.erase i, planeDiscretePairing (k l)
          ((Function.update v[u] i (planeDiscreteLieAction (k i) (plane i a) (v[u] i))) l)
          (v[w] l)) = ∏ l ∈ Finset.univ.erase i, t l := by
        apply Finset.prod_congr rfl
        intro l hli
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hli)]
      have hr : (∏ l ∈ Finset.univ.erase i, planeDiscretePairing (k l) (v[u] l)
          ((Function.update v[w] i (planeDiscreteLieAction (k i) (plane i a) (v[w] i))) l)) =
          ∏ l ∈ Finset.univ.erase i, t l := by
        apply Finset.prod_congr rfl
        intro l hli
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hli)]
      rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi,
        Function.update_self, Function.update_self, hl, hr, ← add_mul, ha, zero_mul]
    have hrow (u : I → Bool × ℕ) :
        b (A (R.basis u)) + (b (R.basis u)).comp A = 0 := by
      apply R.basis.ext
      intro w
      exact hb u w
    intro x y
    have hy : (b.flip y).comp A + b.flip (A y) = 0 := by
      apply R.basis.ext
      intro u
      exact LinearMap.congr_fun (hrow u) y
    exact LinearMap.congr_fun hy x

end ClassicalFPP.OrdinaryInduction.DiscretePlaneTensorRealization
