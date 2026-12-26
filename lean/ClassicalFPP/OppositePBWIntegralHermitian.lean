import ClassicalFPP.OppositePBWCompactHermitian
import ClassicalFPP.OppositePBWIntegralParameters

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct ComplexConjugate Polynomial

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hreal : P.AdjointDefinedOverReal) (Z : GKModule.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ιℂ" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.u.incl
local notation "W" => U Q.u ⊗[ℂ] Z.V
local notation "γ" => Q.leviPairConjugation hreal
local notation "Γ" => Q.ambientPairConjugation hreal
local notation "Δ" => GroupLike.mk Q.determinantCharacter Q.determinantCharacter_groupLike
local notation "Zₙ" => fun n : ℕ ↦ Q.determinantPowerLevi Z (n + 1)
local notation "Xₙ" => fun n : ℕ ↦ Q.oppositeInducedPair (Zₙ n)
local notation "Gₙ" => fun n : ℕ ↦ compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (GKModule.action (Zₙ n)) Q.oppositeLeviProjection)

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hB : AlgebraicPointsSeparate B) (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)

include hB hconn in
set_option maxHeartbeats 800000 in
/-- The Hermitian form of the fixed-coordinate deformation at each even
nonnegative parameter gives an invariant form on the actual algebraic
opposite induction, with the original normalization on the inducing space. -/
theorem exists_oppositePBW_integralInvariantHermitianComparison
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (b : Z.InvariantHermitianForm γ) (hb : b.toForm.Nondegenerate) :
    ∃ (c : TauCeti.Comodule ℂ B (W)) (H : ℝ → (W) →ₗ⋆[ℂ] (W) →ₗ[ℂ] ℂ),
      (∀ t, (H t).IsSymm) ∧ (∀ t ≥ 0, (H t).Nondegenerate) ∧
      (∀ (t : ℝ) (p : WithConv (B →ₐ[ℂ] ℂ)) v w,
        H t (atPoint ((γ).coordinate.point p).ofConv c v) (atPoint p.ofConv c w) =
          H t v w) ∧
      (∀ v w : W, ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = (H t v w).re) ∧
      ∀ n : ℕ, letI := c; let cₙ := twist (V := (W)) ((Δ) ^ n)
        ∃ (e : (W) ≃ₗ[ℂ] (Xₙ n).V) (F : (Xₙ n).InvariantHermitianForm Γ),
          e.toLinearMap.rTensor B ∘ₗ cₙ.coact = (Xₙ n).coact ∘ₗ e.toLinearMap ∧
          (∀ v w : W, F.toForm (e v) (e w) = H (2 * n : ℝ) v w) ∧
          ∀ v w : Z.V, F.toForm (Gₙ n v) (Gₙ n w) = b.toForm v w := by
  obtain ⟨c, E, H, hE, _, hD, hs, hnd, hbase, hAdj, hK, hpoly⟩ :=
    Q.exists_oppositePBW_compactInvariantHermitianFamily hreal Z hB hconn lam hgood hχ b hb
  refine ⟨c, H, hs, hnd, hK, hpoly, fun n ↦ ?_⟩
  let t : ℝ := 2 * n
  obtain ⟨e, he, ha, hc⟩ := Q.oppositePBW_integralCompactLeviComparison Z hB hconn c E hE hD n
  let _ := c
  let cₙ := twist (V := (W)) ((Δ) ^ n)
  let Bₙ : (Xₙ n).V →ₗ⋆[ℂ] (Xₙ n).V →ₗ[ℂ] ℂ :=
    ((H t).comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap
  have hsym : Bₙ.IsSymm := ⟨fun v w ↦ (hs t).eq (e.symm v) (e.symm w)⟩
  have hLie (x : 𝔤) (v w : (Xₙ n).V) :
      Bₙ ((Xₙ n).action x v) w = Bₙ v (-(Xₙ n).action ((Γ).lie x) w) := by
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    change H t (e.symm ((Xₙ n).action x (e v))) (e.symm (e w)) =
      H t (e.symm (e v)) (e.symm (-(Xₙ n).action (complexificationConjugation g₀ x) (e w)))
    rw [← ha x v, ← ha (complexificationConjugation g₀ x) w, map_neg,
      e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
    simpa only [complexEnvelopingAdjoint_ι, neg_smul, map_neg] using hAdj t x v w
  have hCompact (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : (Xₙ n).V) :
      Bₙ (atPoint ((Γ).coordinate.point p).ofConv (Xₙ n).coaction v)
        (atPoint p.ofConv (Xₙ n).coaction w) = Bₙ v w := by
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    let p' := ((γ).coordinate.point p).ofConv
    have hn (q : B →ₐ[ℂ] ℂ) (z : W) :
        atPoint q (Xₙ n).coaction (e z) = e (atPoint q cₙ z) :=
      atPoint_natural q e.toLinearMap hc z
    change H t (e.symm (atPoint p' (Xₙ n).coaction (e v)))
      (e.symm (atPoint p.ofConv (Xₙ n).coaction (e w))) = H t (e.symm (e v)) (e.symm (e w))
    simp only [hn, LinearEquiv.symm_apply_apply, cₙ, atPoint_characterTwist]
    have hunit : conj (p' (((Δ) ^ n : GroupLike ℂ B) : B)) *
        p.ofConv (((Δ) ^ n : GroupLike ℂ B) : B) = 1 := by
      change conj (p' (Q.determinantCharacter ^ n)) * p.ofConv (Q.determinantCharacter ^ n) = 1
      have hdet : conj (p' Q.determinantCharacter) * p.ofConv Q.determinantCharacter = 1 :=
        Q.determinantCharacter_conjugate_mul hreal p
      rw [map_pow, map_pow, map_pow, ← mul_pow, hdet, one_pow]
    have hscalar (a a' : ℂ) (x y : W) :
        H t (a • x) (a' • y) = (conj a * a') * H t x y := by
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    rw [hscalar, hunit, one_mul]
    exact hK t p v w
  let F : (Xₙ n).InvariantHermitianForm Γ := ⟨Bₙ, hsym, hLie, hCompact⟩
  have he' (v w : W) : F.toForm (e v) (e w) = H t v w := by
    change H t (e.symm (e v)) (e.symm (e w)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  refine ⟨e, F, hc, he', fun v w ↦ ?_⟩
  have hgen (v : Z.V) : e ((1 : U Q.u) ⊗ₜ[ℂ] v) = Gₙ n v := by
    simpa only [map_one, one_smul] using he 1 v
  rw [← hgen v, ← hgen w, he']
  exact hbase t v w

end ClassicalFPP.ProperThetaStableParabolic
