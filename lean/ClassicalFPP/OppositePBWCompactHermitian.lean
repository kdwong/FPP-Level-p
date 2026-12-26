import ClassicalFPP.OppositePBWFixedCompactLevi
import ClassicalFPP.OppositeRhoHermitianNondegenerate
import ClassicalFPP.RationalConnectedSesquilinearForm

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct ComplexConjugate Polynomial

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hreal : P.AdjointDefinedOverReal) (Z : GKModule.{v} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ιℂ" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.u.incl
local notation "W" => U Q.u ⊗[ℂ] Z.V
local notation "σ" => Q.leviDeterminantTwist Z.action
local notation "χ" => Q.leviRhoUCharacter
local notation "d" => fun t : ℝ ↦ LieHom.comp
  (characterTwistAt Z.V σ χ (t : ℂ)) Q.oppositeLeviProjection
local notation "I" => fun t : ℝ ↦ compactLieInducedModule Q.oppositeParabolic (d t)
local notation "j" => fun t : ℝ ↦ compactLieInducedGenerator Q.oppositeParabolic (d t)
local notation "γ" => Q.leviPairConjugation hreal
local notation "adj" => complexEnvelopingAdjoint g₀
local notation "J" => Q.oppositeInducedPair (Q.normalizedLevi Z)

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hB : AlgebraicPointsSeparate B) (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)

include hB hconn in
set_option maxHeartbeats 550000 in
/-- For a connected compact Levi, the weakly good enveloping deformation
has a nondegenerate Hermitian form invariant for a single rational
compact Levi action, after removal of the differential twist. -/
theorem exists_oppositePBW_compactInvariantHermitianFamily
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (b : Z.InvariantHermitianForm γ) (hb : b.toForm.Nondegenerate) :
    ∃ (c : TauCeti.Comodule ℂ B (W)) (E : ∀ t : ℝ, (W) ≃ₗ[ℂ] I t)
      (H : ℝ → (W) →ₗ⋆[ℂ] (W) →ₗ[ℂ] ℂ),
      (∀ t a v, E t (a ⊗ₜ[ℂ] v) = inc a • j t v) ∧
      (∃ e : (W) ≃ₗ[ℂ] (J).V,
        e.toLinearMap.rTensor B ∘ₗ c.coact = (J).coact ∘ₗ e.toLinearMap) ∧
      (∀ (t : ℝ) (D : AlgebraicGroupLieAlgebra ℂ B) (z : W),
        let x := Q.leviPair.inclusion D
        (E t).symm (ιℂ (x : 𝔤) • E t z) =
          LinearMap.tensorComponent (tangentFunctional B D) (c.coact z) +
            ((t : ℂ) * χ x) • z) ∧
      (∀ t, (H t).IsSymm) ∧ (∀ t ≥ 0, (H t).Nondegenerate) ∧
      (∀ (t : ℝ) (v w : Z.V), H t ((1 : U Q.u) ⊗ₜ[ℂ] v) ((1 : U Q.u) ⊗ₜ[ℂ] w) =
        b.toForm v w) ∧
      (∀ (t : ℝ) (x : 𝔤) v w,
        H t ((E t).symm (ιℂ x • E t v)) w =
          H t v ((E t).symm (adj (ιℂ x) • E t w))) ∧
      (∀ (t : ℝ) (p : WithConv (B →ₐ[ℂ] ℂ)) v w,
        H t (atPoint ((γ).coordinate.point p).ofConv c v) (atPoint p.ofConv c w) =
          H t v w) ∧
      ∀ v w : W, ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = (H t v w).re := by
  obtain ⟨c, E, hE, he, hD⟩ := Q.exists_oppositePBW_fixedCompactLevi Z
  obtain ⟨F, hF, hbase, hnd, hAdj, hpoly⟩ :=
    Q.exists_nondegeneratePolynomialOppositeHermitianFamily Z lam hgood hχ
      b.toForm b.hermitian hb b.lieInvariant
  let H (t : ℝ) : (W) →ₗ⋆[ℂ] (W) →ₗ[ℂ] ℂ :=
    ((F t).comp (E t).toLinearMap).compl₂ (E t).toLinearMap
  have hsym (t : ℝ) : (H t).IsSymm :=
    ⟨fun u v ↦ (hF t).eq (E t u) (E t v)⟩
  have hnondeg (t : ℝ) (ht : 0 ≤ t) : (H t).Nondegenerate := by
    constructor
    · intro v hv
      apply (E t).injective
      rw [map_zero]
      exact (hnd t ht).1 (E t v) (fun w ↦ by
        obtain ⟨z, rfl⟩ := (E t).surjective w
        exact hv z)
    · intro v hv
      apply (E t).injective
      rw [map_zero]
      exact (hnd t ht).2 (E t v) (fun w ↦ by
        obtain ⟨z, rfl⟩ := (E t).surjective w
        exact hv z)
  refine ⟨c, E, H, hE, he, hD, hsym, hnondeg, ?_, ?_, ?_, ?_⟩
  · intro t v w
    change F t (E t ((1 : U Q.u) ⊗ₜ[ℂ] v)) (E t ((1 : U Q.u) ⊗ₜ[ℂ] w)) = _
    simpa only [hE, map_one, one_smul] using hbase t v w
  · intro t x v w
    change F t (E t ((E t).symm (ιℂ x • E t v))) (E t w) =
      F t (E t v) (E t ((E t).symm (adj (ιℂ x) • E t w)))
    simpa only [LinearEquiv.apply_symm_apply] using hAdj t (ιℂ x) (E t v) (E t w)
  · intro t p u v
    apply sesquilinear_invariant_of_connected (γ).coordinate hB hconn c (H t) ?_ p u v
    intro D x y
    let D' := (γ).coordinate.tangent D
    let Y := Q.leviPair.inclusion D
    let Y' := Q.leviPair.inclusion D'
    have hY : Q.leviConjugation Y = Y' := (γ).inclusion D
    have hYc : complexificationConjugation g₀ (Y' : 𝔤) = (Y : 𝔤) := by
      have h := congrArg (fun a : Q.l ↦ (a : 𝔤)) (Q.leviConjugation_involutive Y)
      change complexificationConjugation g₀ ((Q.leviConjugation Y : Q.l) : 𝔤) = (Y : 𝔤) at h
      rwa [hY] at h
    have hs : conj ((t : ℂ) * χ Y') = -((t : ℂ) * χ Y) := by
      rw [← hY, Q.leviRhoUCharacter_conjugation, map_mul, map_neg,
        Complex.conj_ofReal, Complex.conj_conj, mul_neg]
    have he (D₀ : AlgebraicGroupLieAlgebra ℂ B) (z : W) :
        E t (LinearMap.tensorComponent (tangentFunctional B D₀) (c.coact z)) =
          ιℂ (Q.leviPair.inclusion D₀ : 𝔤) • E t z -
            ((t : ℂ) * χ (Q.leviPair.inclusion D₀)) • E t z := by
      have h := congrArg (E t) (hD t D₀ z)
      simp only [LinearEquiv.apply_symm_apply, map_add, map_smul] at h
      exact eq_sub_of_add_eq h.symm
    have ha : F t (ιℂ (Y' : 𝔤) • E t x) (E t y) =
        F t (E t x) (-(ιℂ (Y : 𝔤) • E t y)) := by
      have h := hAdj t (ιℂ (Y' : 𝔤)) (E t x) (E t y)
      rwa [complexEnvelopingAdjoint_ι, hYc, neg_smul] at h
    change F t (E t (LinearMap.tensorComponent (tangentFunctional B D') (c.coact x))) (E t y) +
      F t (E t x) (E t (LinearMap.tensorComponent (tangentFunctional B D) (c.coact y))) = 0
    rw [he, he]
    change F t (ιℂ (Y' : 𝔤) • E t x - ((t : ℂ) * χ Y') • E t x) (E t y) +
      F t (E t x) (ιℂ (Y : 𝔤) • E t y - ((t : ℂ) * χ Y) • E t y) = 0
    simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, hs, ha, map_neg]
    ring
  · intro x y
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, fun t ↦ by simp⟩
    | add x₁ x₂ h₁ h₂ =>
      obtain ⟨p₁, hp₁⟩ := h₁
      obtain ⟨p₂, hp₂⟩ := h₂
      exact ⟨p₁ + p₂, fun t ↦ by
        simp only [Polynomial.eval_add, map_add, LinearMap.add_apply, Complex.add_re, hp₁, hp₂]⟩
    | tmul a v =>
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, fun t ↦ by simp⟩
      | add y₁ y₂ h₁ h₂ =>
        obtain ⟨p₁, hp₁⟩ := h₁
        obtain ⟨p₂, hp₂⟩ := h₂
        exact ⟨p₁ + p₂, fun t ↦ by simp only [Polynomial.eval_add, map_add, Complex.add_re, hp₁, hp₂]⟩
      | tmul a' w =>
        obtain ⟨p, hp⟩ := hpoly (inc a) (inc a') v w
        refine ⟨p, fun t ↦ ?_⟩
        change p.eval t = (F t (E t (a ⊗ₜ[ℂ] v)) (E t (a' ⊗ₜ[ℂ] w))).re
        rw [hE, hE]
        exact hp t

end ClassicalFPP.ProperThetaStableParabolic
