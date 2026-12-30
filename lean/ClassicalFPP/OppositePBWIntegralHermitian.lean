import SharedGK.Modules.Basic
import ClassicalFPP.OppositePBWCompactHermitian
import ClassicalFPP.OppositePBWIntegralParameters

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct ComplexConjugate Polynomial

namespace ClassicalFPP.Representations

/-- An invariant Hermitian form in linear coordinates induces an invariant
form on the given algebraic pair module, with the prescribed values. -/
theorem exists_invariantHermitianForm_of_coordinates
    {A g W : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] [AddCommGroup W] [Module ℂ W]
    (X : Representations P) (γ : PairConjugation P)
    (c : TauCeti.Comodule ℂ A W) (e : W ≃ₗ[ℂ] X.V)
    (hc : e.toLinearMap.rTensor A ∘ₗ c.coact = X.coact ∘ₗ e.toLinearMap)
    (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hs : H.IsSymm)
    (hL : ∀ (x : g) (v w : W),
      H (e.symm (X.action x (e v))) w = H v (-e.symm (X.action (γ.lie x) (e w))))
    (hK : ∀ (p : WithConv (A →ₐ[ℂ] ℂ)) (v w : W),
      H (atPoint (γ.coordinate.point p).ofConv c v) (atPoint p.ofConv c w) = H v w) :
    ∃ F : X.InvariantHermitianForm γ, ∀ v w : W, F.toForm (e v) (e w) = H v w := by
  let b := (H.comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap
  have hb (v w : W) : b (e v) (e w) = H v w := by
    change H (e.symm (e v)) (e.symm (e w)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  refine ⟨⟨b, ⟨fun v w ↦ hs.eq (e.symm v) (e.symm w)⟩, ?_, ?_⟩, hb⟩
  · intro x v w
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    change H (e.symm (X.action x (e v))) (e.symm (e w)) =
      H (e.symm (e v)) (e.symm (-X.action (γ.lie x) (e w)))
    rw [map_neg, e.symm_apply_apply, e.symm_apply_apply, hL]
  · intro p v w
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    have hn (q : A →ₐ[ℂ] ℂ) (z : W) :
        atPoint q X.coaction (e z) = e (atPoint q c z) :=
      atPoint_natural q e.toLinearMap hc z
    rw [hn, hn, hb, hb, hK]

end ClassicalFPP.Representations

namespace ClassicalFPP.ProperThetaStableParabolic

section

open TauCeti.Comodule

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal)

local notation "δ" => Q.compactLeviCoordinateConjugation hP

/-- In a sesquilinear pairing the two determinant powers cancel at conjugate
points of the compact Levi. The coefficient space is arbitrary. -/
theorem determinantPower_twist_pairing {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ B V) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (n : ℕ) (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : V) :
    letI := c
    let cₙ := twist (V := V) (GroupLike.mk Q.determinantCharacter
      Q.determinantCharacter_groupLike ^ n)
    H (atPoint ((δ).point p).ofConv cₙ v) (atPoint p.ofConv cₙ w) =
      H (atPoint ((δ).point p).ofConv c v) (atPoint p.ofConv c w) := by
  let := c
  let p' := ((δ).point p).ofConv
  let Δ := GroupLike.mk Q.determinantCharacter Q.determinantCharacter_groupLike
  have hu : conj (p' ((Δ ^ n : GroupLike ℂ B) : B)) *
      p.ofConv ((Δ ^ n : GroupLike ℂ B) : B) = 1 := by
    change conj (p' (Q.determinantCharacter ^ n)) * p.ofConv (Q.determinantCharacter ^ n) = 1
    rw [map_pow, map_pow, map_pow, ← mul_pow, Q.determinantCharacter_conjugate_mul hP p, one_pow]
  change H (atPoint p' (twist (V := V) (Δ ^ n)) v)
    (atPoint p.ofConv (twist (V := V) (Δ ^ n)) w) = _
  rw [atPoint_characterTwist, atPoint_characterTwist, map_smulₛₗ H,
    LinearMap.smul_apply, map_smul, smul_smul, hu, one_smul]

end

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hreal : P.AdjointDefinedOverReal) (Z : Representations.{u} Q.leviPair)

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
/-- The canonical inducing vector in the algebraic opposite induction. -/
abbrev oppositePBWGenerator (Y : Representations.{u} Q.leviPair) (v : Y.V) :
    (Q.oppositeInducedPair Y).V :=
  compactLieInducedGenerator Q.oppositeParabolic (Y.action.comp Q.oppositeLeviProjection) v

theorem oppositePBWVector_one (Y : Representations.{u} Q.leviPair) (v : Y.V) :
    Q.oppositePBWVector Y 1 v = Q.oppositePBWGenerator Y v := by
  unfold oppositePBWVector oppositePBWGenerator
  rw [map_one, one_smul]

local notation "Gₙ" => fun n : ℕ ↦ Q.oppositePBWGenerator (Zₙ n)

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
  have hL (x : 𝔤) (v w : W) :
      H t (e.symm ((Xₙ n).action x (e v))) w =
        H t v (-e.symm ((Xₙ n).action ((Γ).lie x) (e w))) := by
    rw [← ha x v, ← ha ((Γ).lie x) w, e.symm_apply_apply, e.symm_apply_apply]
    exact (hAdj t x v w).trans (congrArg (H t v)
      (conjugateGenerator_in_coordinates (E t) x (complexificationConjugation g₀ x) rfl w))
  have hCompact (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : W) :
      H t (atPoint ((Γ).coordinate.point p).ofConv cₙ v) (atPoint p.ofConv cₙ w) =
        H t v w :=
    (Q.determinantPower_twist_pairing hreal c (H t) n p v w).trans (hK t p v w)
  obtain ⟨F, hF⟩ := (Xₙ n).exists_invariantHermitianForm_of_coordinates
    (Γ) cₙ e hc (H t) (hs t) hL hCompact
  refine ⟨e, F, hc, hF, fun v w ↦ ?_⟩
  have hgen (v : Z.V) : e ((1 : U Q.u) ⊗ₜ[ℂ] v) = Gₙ n v :=
    (he 1 v).trans (Q.oppositePBWVector_one (Zₙ n) v)
  rw [← hgen v, ← hgen w, hF]
  exact hbase t v w

end ClassicalFPP.ProperThetaStableParabolic
