import ClassicalFPP.SectionThreeAlgebraicMixedPairing
import ClassicalFPP.PairHermitianDual

/-! Differentiation of the compact Hermitian pairing along complex
tangent directions. The first coefficient is differentiated along the
conjugate direction. -/

noncomputable section

open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.RationalComodule

variable {B X Y E : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup E] [Module ℂ E]
    (γ : CoordinateConjugation B) (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B X) (d : TauCeti.Comodule ℂ B Y)
    (e : X →ₗ[ℂ] E) (f : Y →ₗ[ℂ] E) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)

local notation "bar" => ConjugateSpace.of X
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

open private mixedCoefficientFunctional from ClassicalFPP.SectionThreeAlgebraicMixedPairing

local notation "coef" => mixedEvaluationCoefficient γ hB c d e f b

/-- A complex infinitesimal translation differentiates the conjugated
coefficient along the conjugate tangent vector. -/
theorem mixedEvaluationCoefficient_complex_differential
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (p : Points) (hp : γ.point p = p) (x : X) (y : Y) :
    letI := c
    letI := d
    p.ofConv (compactLeftDifferential D (coef x y)) =
      b (e (lieAction X (γ.tangent D) (atPoint p.ofConv c x))) (f (atPoint p.ofConv d y)) +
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
      coactComponent (tangentFunctional B D) (bar v) = bar (letI := c; lieAction X (γ.tangent D) v) := by
    change LinearMap.tensorComponent (tangentFunctional B D) (conjugateCoactionMap γ c (bar v)) = _
    rw [conjugateCoactionMap_component, γ.functional_tangent]
    rfl
  rw [hc]
  rfl

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.GKCoordinates

open ClassicalFPP.RationalComodule

variable {B g E : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup E] [Module ℂ E] {P : GKCoordinates B g} [P.Presentation] (X Y : Representations P)
    (Γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
    (evX : X.V →ₗ[ℂ] E) (evY : Y.V →ₗ[ℂ] E)
    (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (Λ : B →ₗ[ℂ] ℂ)

local notation "γ" => Γ.coordinate
local notation "coef" => mixedEvaluationCoefficient γ hB X.coaction Y.coaction evX evY b

local notation "pairing" => algebraicMixedEvaluationForm X Y γ hB evX evY b Λ

/-- The Lie invariance of the pairing follows from the trace identity
on the parabolic. Neither the basis nor the chosen splitting must be
defined over the reals. -/
theorem algebraicMixedEvaluationForm_complex_invariant
    {K : Type*} (p : K → WithConv (B →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, Γ.coordinate.point (p k) = p k)
    (hΛ : CompactHecke.IsLeftIntegral (toConv Λ))
    {I : Type*} [Fintype I] (D : I → AlgebraicGroupLieAlgebra ℂ B)
    (hAdj : ∀ i w, letI := P.adjoint; lieAction g (D i) w = ⁅P.inclusion (D i), w⁆)
    (a : g →ₗ[ℂ] g) (c : I → g →ₗ[ℂ] ℂ) (tr : g →ₗ[ℂ] ℂ)
    (hsplit : ∀ w, w = a w + ∑ i, c i w • P.inclusion (D i))
    (htrace : ∀ w, ∑ i, c i ⁅P.inclusion (D i), w⁆ = tr w)
    (Z : g)
    (hpar : ∀ w x y,
      b (evX (X.action (Γ.lie (a w)) x)) (evY y) + b (evX x) (evY (Y.action (a w) y)) =
        tr w * b (evX x) (evY y))
    (x : X.V) (y : Y.V) :
    pairing (X.action (Γ.lie Z) x) y + pairing x (Y.action Z y) = 0 := by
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
      coef (X.action (Γ.lie Z) x) y + coef x (Y.action Z y) =
        ∑ i, compactLeftDifferential (D i) (a₀ i * coef x y) := by
    apply hsep
    intro k
    let w := atPoint (p k).ofConv P.adjoint Z
    let u := atPoint (p k).ofConv X.coaction x
    let v := atPoint (p k).ofConv Y.coaction y
    have h1 : (p k).ofConv (coef (X.action (Γ.lie Z) x) y + coef x (Y.action Z y)) =
        b (evX (X.action (Γ.lie w) u)) (evY v) + b (evX u) (evY (Y.action w v)) := by
      rw [map_add, mixedEvaluationCoefficient_atPoint, mixedEvaluationCoefficient_atPoint, hp,
        X.atPoint_action, Y.atPoint_action]
      unfold w
      rw [Γ.adjoint, hp]
    have ha (i : I) :
        (p k).ofConv (compactLeftDifferential (D i) (coef x y)) =
          b (evX (X.action (P.inclusion (Γ.coordinate.tangent (D i))) u)) (evY v) +
          b (evX u) (evY (Y.action (P.inclusion (D i)) v)) := by
      rw [mixedEvaluationCoefficient_complex_differential γ hB X.coaction Y.coaction evX evY b
        (D i) (p k) (hp k)]
      rw [show lieAction X.V (Γ.coordinate.tangent (D i)) u = X.action (P.inclusion (Γ.coordinate.tangent (D i))) u from
          (DFunLike.congr_fun (X.differential (Γ.coordinate.tangent (D i))) u).symm,
        show lieAction Y.V (D i) v = Y.action (P.inclusion (D i)) v from
          (DFunLike.congr_fun (Y.differential (D i)) v).symm]
    rw [h1, map_sum]
    simp_rw [compactLeftDifferential_mul hB, map_add, map_mul, hcoeffD, hcoeff, ha,
      mixedEvaluationCoefficient_atPoint, hp k]
    change _ = ∑ i, (c i ⁅P.inclusion (D i), w⁆ * b (evX u) (evY v) +
      c i w * (b (evX (X.action (P.inclusion (Γ.coordinate.tangent (D i))) u)) (evY v) +
        b (evX u) (evY (Y.action (P.inclusion (D i)) v))))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htrace]
    conv_lhs =>
      rw [show X.action (Γ.lie w) = X.action (Γ.lie (a w + ∑ i, c i w • P.inclusion (D i))) from
        congrArg X.action (congrArg Γ.lie (hsplit w))]
      rw [show Y.action w = Y.action (a w + ∑ i, c i w • P.inclusion (D i)) from congrArg Y.action (hsplit w)]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_smulₛₗ, smul_eq_mul, starRingEnd_apply, star_star, Γ.inclusion]
    rw [add_add_add_comm, hpar w u v, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_add]
  change Λ (coef (X.action (Γ.lie Z) x) y) + Λ (coef x (Y.action Z y)) = 0
  rw [← map_add, he, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ compactLeftDifferential_functional_zero Λ hΛ (D i) _

end ClassicalFPP.GKCoordinates
