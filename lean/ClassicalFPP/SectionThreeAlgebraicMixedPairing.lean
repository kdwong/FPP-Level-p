import ClassicalFPP.PairTensor
import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives
import ClassicalFPP.ConjugateComodule
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.RationalComodule

variable {B X Y E : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup E] [Module ℂ E]
    (γ : CoordinateConjugation B) (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B X) (d : TauCeti.Comodule ℂ B Y)
    (e : X →ₗ[ℂ] E) (f : Y →ₗ[ℂ] E) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)

local notation "bar" => ConjugateSpace.of X
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

private def mixedCoefficientFunctional : Module.Dual ℂ (ConjugateSpace X ⊗[ℂ] Y) :=
  TensorProduct.lift
    { toFun := fun x ↦ (b (e x.val)).comp f
      map_add' := by
        intro x y
        ext z
        change b (e (x.val + y.val)) (f z) = b (e x.val) (f z) + b (e y.val) (f z)
        rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := by
        intro a x
        ext z
        change b (e (conj a • x.val)) (f z) = a • b (e x.val) (f z)
        rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, Complex.conj_conj] }

/-- The matrix coefficient of the Hermitian evaluation for the two
original rational compact representations. -/
def mixedEvaluationCoefficient : X →ₗ⋆[ℂ] Y →ₗ[ℂ] B := by
  letI := conjugateCoaction γ c hB
  letI := d
  letI := TauCeti.Comodule.tensor ℂ B (ConjugateSpace X) Y
  exact LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ matrixCoefficient (C := B) (mixedCoefficientFunctional e f b) (bar x ⊗ₜ[ℂ] y))
    (by intro x y z; rw [map_add, TensorProduct.add_tmul, matrixCoefficient_add])
    (by intro a x y; rw [map_smulₛₗ, ← TensorProduct.smul_tmul', matrixCoefficient_smul])
    (by intro x y z; rw [TensorProduct.tmul_add, matrixCoefficient_add])
    (by intro a x y; rw [TensorProduct.tmul_smul, matrixCoefficient_smul]; rfl)

local notation "coef" => mixedEvaluationCoefficient γ hB c d e f b

theorem mixedEvaluationCoefficient_atPoint (p : Points) (x : X) (y : Y) :
    p.ofConv (coef x y) =
      b (e (atPoint (γ.point p).ofConv c x)) (f (atPoint p.ofConv d y)) := by
  let c₀ := conjugateCoaction γ c hB
  letI := c₀
  letI := d
  let c₁ := TauCeti.Comodule.tensor ℂ B (ConjugateSpace X) Y
  letI := c₁
  change p.ofConv (matrixCoefficient (C := B) (mixedCoefficientFunctional e f b) (bar x ⊗ₜ[ℂ] y)) = _
  rw [matrixCoefficient_atPoint c₁, atPoint_tensor, conjugateCoaction_atPoint]
  rfl

/-- Differentiation at a compact point acts on the two coefficient
vectors after evaluation at that point. -/
theorem mixedEvaluationCoefficient_leftDifferential_atPoint
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (hD : γ.functional (tangentFunctional B D) = tangentFunctional B D)
    (p : Points) (hp : γ.point p = p) (x : X) (y : Y) :
    letI := c
    letI := d
    p.ofConv (compactLeftDifferential D (coef x y)) =
      b (e (lieAction X D (atPoint p.ofConv c x))) (f (atPoint p.ofConv d y)) +
      b (e (atPoint p.ofConv c x)) (f (lieAction Y D (atPoint p.ofConv d y))) := by
  let c₀ := conjugateCoaction γ c hB
  letI := c₀
  letI := d
  let c₁ := TauCeti.Comodule.tensor ℂ B (ConjugateSpace X) Y
  letI := c₁
  change p.ofConv (compactLeftDifferential D
    (matrixCoefficient (C := B) (mixedCoefficientFunctional e f b) (bar x ⊗ₜ[ℂ] y))) = _
  rw [compactLeftDifferential_matrixCoefficient c₁, matrixCoefficient_atPoint c₁,
    atPoint_tensor, conjugateCoaction_atPoint, hp, LinearMap.comp_apply, lieAction_apply,
    differential_tensor, map_add]
  have hc (v : X) :
      coactComponent (tangentFunctional B D) (bar v) = bar (letI := c; lieAction X D v) := by
    change LinearMap.tensorComponent (tangentFunctional B D) (conjugateCoactionMap γ c (bar v)) = _
    rw [conjugateCoactionMap_component, hD]
    rfl
  rw [hc]
  rfl

/-- A positive definite inducing form gives a strictly positive
coordinate pairing when translated inducing evaluations separate vectors. -/
theorem mixedEvaluationCoefficient_positive
    {K : Type*} (p : K → Points) (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, γ.point (p k) = p k)
    (hstar : ∀ k a, (p k).ofConv (γ.equiv a) = conj ((p k).ofConv a))
    (Λ : B →ₗ[ℂ] ℂ) (hΛ : ∀ a ≠ 0, 0 < (Λ (γ.equiv a * a)).re)
    (hs : b.IsSymm) (hb : ∀ u ≠ 0, 0 < (b u u).re)
    (he : ∀ x, (∀ k, e (atPoint (p k).ofConv c x) = 0) → x = 0)
    (x : X) (hx : x ≠ 0) :
    let C₀ := mixedEvaluationCoefficient γ hB c c e e b
    0 < (Λ (C₀ x x)).re := by
  classical
  intro C₀
  letI := c
  obtain ⟨S, hS, hxS⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := B) x
  letI : Module.Finite ℂ S := hS
  let W := S.toSubmodule.map e
  let eS : S →ₗ[ℂ] W := (e.comp S.subtype.toLinearMap).codRestrict W fun v ↦
    ⟨v.val, v.property, rfl⟩
  letI : FiniteDimensional ℂ W := Module.Finite.of_surjective eS (by
      rintro ⟨v, ⟨w, hw, rfl⟩⟩
      exact ⟨⟨w, hw⟩, rfl⟩)
  letI : InnerProductSpace.Core ℂ E :=
    { inner := fun x y ↦ b x y
      conj_inner_symm := fun x y ↦ hs.eq _ _
      re_inner_nonneg := by
        intro y
        by_cases hz : y = 0
        · simp [hz]
        · exact (hb y hz).le
      add_left := by intro x y z; simp
      smul_left := by intro x y a; simp
      definite := fun x hx ↦ by
        by_contra h
        exact (ne_of_gt (hb x h)) (by rw [hx, Complex.zero_re]) }
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore inferInstance
  let u := stdOrthonormalBasis ℂ W
  let cS := S.instComodule
  letI := cS
  let z : S := ⟨x, hxS⟩
  let a (i : Fin (Module.finrank ℂ W)) : B :=
    matrixCoefficient (C := B) ((u.toBasis.coord i).comp eS) z
  have ha (k : K) (i : Fin (Module.finrank ℂ W)) :
      (p k).ofConv (a i) = inner ℂ (u i) (eS (atPoint (p k).ofConv cS z)) := by
    rw [show a i = matrixCoefficient (C := B) ((u.toBasis.coord i).comp eS) z from rfl,
      matrixCoefficient_atPoint cS]
    exact u.repr_apply_apply _ _
  have hval (k : K) : (eS (atPoint (p k).ofConv cS z)).val = e (atPoint (p k).ofConv c x) := by
    have h := atPoint_natural (p k).ofConv (TauCeti.Subcomodule.subtype S).toLinearMap
      (TauCeti.Subcomodule.subtype S).map_coact z
    exact congrArg e h.symm
  have hC : C₀ x x = ∑ i, γ.equiv (a i) * a i := by
    apply hsep
    intro k
    rw [mixedEvaluationCoefficient_atPoint, hp k, ← hval k, map_sum]
    simp only [map_mul, hstar, ha, inner_conj_symm]
    let v := eS (atPoint (p k).ofConv cS z)
    change inner ℂ v v = ∑ i, inner ℂ v (u i) * inner ℂ (u i) v
    exact (u.sum_inner_mul_inner v v).symm
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx (he x fun k ↦ ?_)
    rw [← hval]
    suffices h0 : eS (atPoint (p k).ofConv cS z) = 0 by rw [h0]; rfl
    apply u.repr.injective
    ext j
    rw [u.repr_apply_apply, ← ha k j, h j, map_zero, map_zero, PiLp.zero_apply]
  rw [hC, map_sum, Complex.re_sum]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, hΛ _ hi⟩
  by_cases hj : a j = 0
  · simp [hj]
  · exact (hΛ _ hj).le

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.GKCoordinates

open ClassicalFPP.RationalComodule

variable {B g E : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup E] [Module ℂ E] {P : GKCoordinates B g} [P.Presentation] (X Y : Representations P)
    (γ : CoordinateConjugation B) (hB : AlgebraicPointsSeparate B)
    (evX : X.V →ₗ[ℂ] E) (evY : Y.V →ₗ[ℂ] E)
    (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (Λ : B →ₗ[ℂ] ℂ)

local notation "coef" => mixedEvaluationCoefficient γ hB X.coaction Y.coaction evX evY b

/-- Application of the compact coordinate functional to the mixed
evaluation coefficient. -/
def algebraicMixedEvaluationForm : X.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ :=
  (coef).compr₂ₛₗ Λ

theorem algebraicMixedEvaluationForm_apply (x : X.V) (y : Y.V) :
    algebraicMixedEvaluationForm X Y γ hB evX evY b Λ x y = Λ (coef x y) := rfl

local notation "pairing" => algebraicMixedEvaluationForm X Y γ hB evX evY b Λ

/-- The two compact realizations normalize the mixed form by the same
positive compact form. Invariance under compact points follows from the
invariance of the coordinate functional. -/
theorem algebraicMixedEvaluationForm_compact_normalization
    {K : Type*} [Group K] (p : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, γ.point (p k) = p k)
    (hstar : ∀ k a, (p k).ofConv (γ.equiv a) = conj ((p k).ofConv a))
    (htr : ∀ k a, Λ (atPoint (p k).ofConv (inferInstance : TauCeti.Comodule ℂ B B) a) = Λ a)
    (hreal : ∀ a, Λ (γ.equiv a) = conj (Λ a))
    (hpos : ∀ a ≠ 0, 0 < (Λ (γ.equiv a * a)).re)
    (hs : b.IsSymm) (hb : ∀ e ≠ 0, 0 < (b e e).re)
    (hsepX : ∀ x, (∀ k, evX (atPoint (p k).ofConv X.coaction x) = 0) → x = 0)
    (e : Representation.Equiv ((pointRepresentation X.coaction).comp p) ((pointRepresentation Y.coaction).comp p))
    (he : ∀ x, evY (e x) = evX x) :
    ∃ H : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ (∀ x ≠ 0, 0 < (H x x).re) ∧
      (∀ x y, pairing x (e y) = H x y) ∧
      (pairing).SeparatingLeft ∧
      ∀ k x y, pairing (atPoint (p k).ofConv X.coaction x)
        (atPoint (p k).ofConv Y.coaction y) = pairing x y := by
  let C₀ := mixedEvaluationCoefficient γ hB X.coaction X.coaction evX evX b
  let H := C₀.compr₂ₛₗ Λ
  have hsame (x y : X.V) : coef x (e y) = C₀ x y := by
    apply hsep
    intro k
    rw [mixedEvaluationCoefficient_atPoint, mixedEvaluationCoefficient_atPoint, hp k]
    have h := e.toIntertwiningMap.isIntertwining _ _ k y
    change e (atPoint (p k).ofConv X.coaction y) = atPoint (p k).ofConv Y.coaction (e y) at h
    rw [← h, he]
  have hsym (x y : X.V) : γ.equiv (C₀ y x) = C₀ x y := by
    apply hsep
    intro k
    rw [hstar, mixedEvaluationCoefficient_atPoint, mixedEvaluationCoefficient_atPoint, hp k]
    exact hs.eq _ _
  have hsymH : H.IsSymm := by
    constructor
    intro x y
    change conj (Λ (C₀ x y)) = Λ (C₀ y x)
    rw [← hreal, hsym y x]
  have hposH (x : X.V) (hx : x ≠ 0) : 0 < (H x x).re :=
    mixedEvaluationCoefficient_positive γ hB X.coaction evX b
      (fun k ↦ p k) hsep hp hstar Λ hpos hs hb hsepX x hx
  have hsameH (x y : X.V) : pairing x (e y) = H x y := congrArg Λ (hsame x y)
  refine ⟨H, hsymH, hposH, hsameH, ?_, ?_⟩
  · intro x hx
    by_contra hn
    exact (ne_of_gt (hposH x hn)) (by rw [← hsameH x x, hx, Complex.zero_re])
  · intro k x y
    have hc : coef (atPoint (p k).ofConv X.coaction x) (atPoint (p k).ofConv Y.coaction y) =
        atPoint (p k).ofConv (inferInstance : TauCeti.Comodule ℂ B B) (coef x y) := by
      apply hsep
      intro j
      rw [mixedEvaluationCoefficient_atPoint, hp j, ← atPoint_convMul, ← atPoint_convMul]
      rw [regular_atPoint_eval, mixedEvaluationCoefficient_atPoint, ← map_mul p, hp (j * k)]
    change Λ (coef (atPoint (p k).ofConv X.coaction x) (atPoint (p k).ofConv Y.coaction y)) = Λ (coef x y)
    rw [hc, htr]

/-- The algebraic compact coefficient pairing is Lie invariant in any
direction for which the inducing and compact traces agree. -/
theorem algebraicMixedEvaluationForm_lieInvariant
    {K : Type*} (p : K → WithConv (B →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, γ.point (p k) = p k)
    (hΛ : CompactHecke.IsLeftIntegral (toConv Λ))
    {I : Type*} [Fintype I] (D : I → AlgebraicGroupLieAlgebra ℂ B)
    (hD : ∀ i, γ.functional (tangentFunctional B (D i)) = tangentFunctional B (D i))
    (hAdj : ∀ i w, letI := P.adjoint; lieAction g (D i) w = ⁅P.inclusion (D i), w⁆)
    (a : g →ₗ[ℂ] g) (c : I → g →ₗ[ℂ] ℂ) (tr : g →ₗ[ℂ] ℂ)
    (hsplit : ∀ w, w = a w + ∑ i, c i w • P.inclusion (D i))
    (htrace : ∀ w, ∑ i, c i ⁅P.inclusion (D i), w⁆ = tr w)
    (Z : g)
    (hreal : ∀ i k, conj (c i (atPoint (p k).ofConv P.adjoint Z)) =
      c i (atPoint (p k).ofConv P.adjoint Z))
    (hpar : ∀ k x y,
      let w := atPoint (p k).ofConv P.adjoint Z
      b (evX (X.action (a w) x)) (evY y) + b (evX x) (evY (Y.action (a w) y)) =
        tr w * b (evX x) (evY y))
    (x : X.V) (y : Y.V) :
    pairing (X.action Z x) y + pairing x (Y.action Z y) = 0 := by
  classical
  letI := P.adjoint
  letI := X.coaction
  letI := Y.coaction
  let a₀ (i : I) := matrixCoefficient (C := B) (c i) Z
  have hcoeff (k : K) (i : I) : (p k).ofConv (a₀ i) = c i (atPoint (p k).ofConv P.adjoint Z) :=
    matrixCoefficient_atPoint P.adjoint (p k) (c i) Z
  have hcoeffD (k : K) (i : I) :
      (p k).ofConv (compactLeftDifferential (D i) (a₀ i)) =
        c i ⁅P.inclusion (D i), atPoint (p k).ofConv P.adjoint Z⁆ := by
    rw [compactLeftDifferential_matrixCoefficient P.adjoint, matrixCoefficient_atPoint P.adjoint,
      LinearMap.comp_apply, hAdj]
  have he :
      coef (X.action Z x) y + coef x (Y.action Z y) =
        ∑ i, compactLeftDifferential (D i) (a₀ i * coef x y) := by
    apply hsep
    intro k
    let w := atPoint (p k).ofConv P.adjoint Z
    let u := atPoint (p k).ofConv X.coaction x
    let v := atPoint (p k).ofConv Y.coaction y
    have h1 : (p k).ofConv (coef (X.action Z x) y + coef x (Y.action Z y)) =
        b (evX (X.action w u)) (evY v) + b (evX u) (evY (Y.action w v)) := by
      rw [map_add, mixedEvaluationCoefficient_atPoint, mixedEvaluationCoefficient_atPoint, hp,
        X.atPoint_action, Y.atPoint_action]
    have ha (i : I) :
        (p k).ofConv (compactLeftDifferential (D i) (coef x y)) =
          b (evX (X.action (P.inclusion (D i)) u)) (evY v) +
          b (evX u) (evY (Y.action (P.inclusion (D i)) v)) := by
      rw [mixedEvaluationCoefficient_leftDifferential_atPoint γ hB X.coaction Y.coaction evX evY b
        (D i) (hD i) (p k) (hp k)]
      rw [show lieAction X.V (D i) u = X.action (P.inclusion (D i)) u from
          (DFunLike.congr_fun (X.differential (D i)) u).symm,
        show lieAction Y.V (D i) v = Y.action (P.inclusion (D i)) v from
          (DFunLike.congr_fun (Y.differential (D i)) v).symm]
    rw [h1, map_sum]
    simp_rw [compactLeftDifferential_mul hB, map_add, map_mul, hcoeffD, hcoeff, ha,
      mixedEvaluationCoefficient_atPoint, hp k]
    change _ = ∑ i, (c i ⁅P.inclusion (D i), w⁆ * b (evX u) (evY v) +
      c i w * (b (evX (X.action (P.inclusion (D i)) u)) (evY v) +
        b (evX u) (evY (Y.action (P.inclusion (D i)) v))))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htrace]
    conv_lhs =>
      rw [show X.action w = X.action (a w + ∑ i, c i w • P.inclusion (D i)) from congrArg X.action (hsplit w)]
      rw [show Y.action w = Y.action (a w + ∑ i, c i w • P.inclusion (D i)) from congrArg Y.action (hsplit w)]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_smulₛₗ, smul_eq_mul, starRingEnd_apply, hreal]
    rw [add_add_add_comm, hpar k u v, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : star (c i w) = c i w := hreal i k
    rw [mul_add, hi]
  change Λ (coef (X.action Z x) y) + Λ (coef x (Y.action Z y)) = 0
  rw [← map_add, he, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ compactLeftDifferential_functional_zero Λ hΛ (D i) _

end ClassicalFPP.GKCoordinates
