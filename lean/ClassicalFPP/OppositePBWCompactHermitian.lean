import SharedGK.Modules.Basic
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
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hreal : P.AdjointDefinedOverReal) (Z : Representations.{v} Q.leviPair)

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

private theorem nondegenerate_along_equiv {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (e : V₁ ≃ₗ[ℂ] V₂) (b : V₂ →ₗ⋆[ℂ] V₂ →ₗ[ℂ] ℂ) (h : b.Nondegenerate) :
    ((b.comp e.toLinearMap).compl₂ e.toLinearMap).Nondegenerate := by
  refine ⟨fun v hv ↦ e.map_eq_zero_iff.mp (h.1 _ ?_),
    fun v hv ↦ e.map_eq_zero_iff.mp (h.2 _ ?_)⟩
  · exact e.surjective.forall.mpr hv
  · exact e.surjective.forall.mpr hv

private theorem shifted_pairing_cancels {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x y a z : V) (s t : ℂ)
    (hst : conj s = -t) (had : b (a + s • x) y = b x (-(z + t • y))) :
    b a y + b x z = 0 := by
  simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, RingHom.id_apply, hst, map_neg] at had
  linear_combination had

omit [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
/-- In linear coordinates the adjoint of a Lie generator acts by minus
its complex conjugate. -/
theorem conjugateGenerator_in_coordinates {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Module (U 𝔤) N]
    (e : M ≃ₗ[ℂ] N) (x y : 𝔤) (hxy : complexificationConjugation g₀ x = y) (z : M) :
    e.symm (adj (ιℂ x) • e z) = -e.symm (ιℂ y • e z) := by
  rw [complexEnvelopingAdjoint_ι, hxy, neg_smul, map_neg]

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
  have hnondeg (t : ℝ) (ht : 0 ≤ t) : (H t).Nondegenerate :=
    nondegenerate_along_equiv (E t) (F t) (hnd t ht)
  have hAdj' (t : ℝ) (x : 𝔤) (v w : W) :
      H t ((E t).symm (ιℂ x • E t v)) w =
        H t v ((E t).symm (adj (ιℂ x) • E t w)) := by
    change F t (E t ((E t).symm (ιℂ x • E t v))) (E t w) =
      F t (E t v) (E t ((E t).symm (adj (ιℂ x) • E t w)))
    simpa only [LinearEquiv.apply_symm_apply] using hAdj t (ιℂ x) (E t v) (E t w)
  refine ⟨c, E, H, hE, he, hD, hsym, hnondeg, ?_, hAdj', ?_, ?_⟩
  · intro t v w
    change F t (E t ((1 : U Q.u) ⊗ₜ[ℂ] v)) (E t ((1 : U Q.u) ⊗ₜ[ℂ] w)) = _
    simpa only [hE, map_one, one_smul] using hbase t v w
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
    have ha := (hAdj' t (Y' : 𝔤) x y).trans (congrArg (H t x)
      (conjugateGenerator_in_coordinates (E t) (Y' : 𝔤) (Y : 𝔤) hYc y))
    apply shifted_pairing_cancels (H t) x y _ _ _ _ hs
    exact (congrArg (fun z ↦ H t z y) (hD t D' x).symm).trans
      (ha.trans (congrArg (fun z ↦ H t x (-z)) (hD t D y)))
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
        exact (hp t).trans (congrArg₂ (fun x y : I t ↦ (F t x y).re)
          (hE t a v).symm (hE t a' w).symm)

end ClassicalFPP.ProperThetaStableParabolic
