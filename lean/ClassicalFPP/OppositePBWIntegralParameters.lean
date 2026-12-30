import SharedGK.Modules.Basic
import ClassicalFPP.OppositePBWFixedCompactLevi
import ClassicalFPP.DeterminantTwistInfinitesimalCharacter
import ClassicalFPP.RationalConnectedIntertwiners
import SharedGK.CharacterTwists.CharacterData

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

/-- A rational character twist multiplies a point action by the value of
the character at that point. -/
theorem atPoint_characterTwist {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] (c : GroupLike ℂ B) (d : TauCeti.Comodule ℂ B V)
    (p : B →ₐ[ℂ] ℂ) (v : V) :
    atPoint p (letI := d; twist (V := V) c) v = p (c : B) • atPoint p d v := by
  change LinearMap.tensorComponent p.toLinearMap (shift V (c : B) (d.coact v)) =
    p (c : B) • LinearMap.tensorComponent p.toLinearMap (d.coact v)
  induction d.coact v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul v b => simp [shift, LinearMap.lTensor_tmul, smul_smul]

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{v} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ιℂ" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.u.incl
local notation "W" => U Q.u ⊗[ℂ] Z.V
local notation "σ" => Q.leviDeterminantTwist Z.action
local notation "χ" => Q.leviRhoUCharacter
local notation "σₜ" => fun t : ℝ ↦ characterTwistAt Z.V σ χ (t : ℂ)
local notation "d" => fun t : ℝ ↦ LieHom.comp (σₜ t) Q.oppositeLeviProjection
local notation "I" => fun t : ℝ ↦ compactLieInducedModule Q.oppositeParabolic (d t)
local notation "j" => fun t : ℝ ↦ compactLieInducedGenerator Q.oppositeParabolic (d t)

local notation "Zₙ" => fun n : ℕ ↦ Q.determinantPowerLevi Z (n + 1)
local notation "Xₙ" => fun n : ℕ ↦ Q.oppositeInducedPair (Zₙ n)
local notation "Δ" => GroupLike.mk Q.determinantCharacter Q.determinantCharacter_groupLike

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hB : AlgebraicPointsSeparate B) (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)

/-- The PBW vector in the opposite induced module, with its inducing vector fixed. -/
abbrev oppositePBWVector (Y : Representations.{v} Q.leviPair) (a : U Q.u) (v : Y.V) :
    (Q.oppositeInducedPair Y).V :=
  (inc a • compactLieInducedGenerator Q.oppositeParabolic
    (Y.action.comp Q.oppositeLeviProjection) v :
    compactLieInducedModule Q.oppositeParabolic (Y.action.comp Q.oppositeLeviProjection))

omit [P.pairCoordinates.Presentation] in
include hB hconn in
set_option maxHeartbeats 480000 in
/-- An identification of the inducing action determines the isomorphism in PBW
coordinates. Agreement of differentials implies equivariance for the connected
compact Levi. -/
private theorem oppositePBW_compare (Y : Representations.{v} Q.leviPair)
    (η : Q.l →ₗ⁅ℂ⁆ Module.End ℂ Y.V) (hη : η = Y.action)
    (c : TauCeti.Comodule ℂ B (U Q.u ⊗[ℂ] Y.V))
    (E : (U Q.u ⊗[ℂ] Y.V) ≃ₗ[ℂ] compactLieInducedModule Q.oppositeParabolic
      (η.comp Q.oppositeLeviProjection))
    (hE : ∀ (a : U Q.u) (v : Y.V), E (a ⊗ₜ[ℂ] v) = inc a •
      compactLieInducedGenerator Q.oppositeParabolic (η.comp Q.oppositeLeviProjection) v)
    (hD : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (z : U Q.u ⊗[ℂ] Y.V),
      LinearMap.tensorComponent (tangentFunctional B D) (c.coact z) =
        E.symm (ιℂ (Q.leviPair.inclusion D : 𝔤) • E z)) :
    let X := Q.oppositeInducedPair Y
    ∃ e : (U Q.u ⊗[ℂ] Y.V) ≃ₗ[ℂ] X.V,
      (∀ (a : U Q.u) (v : Y.V), e (a ⊗ₜ[ℂ] v) = Q.oppositePBWVector Y a v) ∧
      (∀ (x : 𝔤) (z : U Q.u ⊗[ℂ] Y.V), e (E.symm (ιℂ x • E z)) = X.action x (e z)) ∧
      e.toLinearMap.rTensor B ∘ₗ c.coact = X.coact ∘ₗ e.toLinearMap := by
  subst η
  intro X
  let := c
  let := X.coaction
  refine ⟨E, hE, fun x z ↦ E.apply_symm_apply _, ?_⟩
  apply colinear_of_lieIntertwining_of_connected hB hconn
  intro D z
  change E (LinearMap.tensorComponent (tangentFunctional B D) (c.coact z)) =
    LinearMap.tensorComponent (tangentFunctional B D) (X.coact (E z))
  have hi : ((Q.leviPair.inclusion D : Q.l) : 𝔤) = Q.ambientPair.inclusion D :=
    DFunLike.congr_fun Q.levi_inclusion D
  rw [hD, LinearEquiv.apply_symm_apply, hi]
  exact LinearMap.congr_fun (X.differential D) (E z)

include hB hconn in
set_option maxHeartbeats 480000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- At each nonnegative even parameter, the fixed rational action tensored
with the corresponding determinant power gives the actual compact Levi
action on opposite induction. The equivalence is the one determined by
the enveloping coordinates and the inducing generators. -/
theorem oppositePBW_integralCompactLeviComparison
    (c : TauCeti.Comodule ℂ B (W)) (E : ∀ t : ℝ, (W) ≃ₗ[ℂ] I t)
    (hE : ∀ (t : ℝ) (a : U Q.u) (v : Z.V), E t (a ⊗ₜ[ℂ] v) = inc a • j t v)
    (hD : ∀ (t : ℝ) (D : AlgebraicGroupLieAlgebra ℂ B) (z : W),
      let x := Q.leviPair.inclusion D
      (E t).symm (ιℂ (x : 𝔤) • E t z) =
        LinearMap.tensorComponent (tangentFunctional B D) (c.coact z) +
          ((t : ℂ) * χ x) • z)
    (n : ℕ) :
    letI := c
    let cₙ := twist (V := (W)) ((Δ) ^ n)
    let t : ℝ := 2 * n
    ∃ e : (W) ≃ₗ[ℂ] (Xₙ n).V,
      (∀ (a : U Q.u) (v : Z.V), e (a ⊗ₜ[ℂ] v) = Q.oppositePBWVector (Zₙ n) a v) ∧
      (∀ (x : 𝔤) (z : W), e ((E t).symm (ιℂ x • E t z)) = (Xₙ n).action x (e z)) ∧
      e.toLinearMap.rTensor B ∘ₗ cₙ.coact = (Xₙ n).coact ∘ₗ e.toLinearMap := by
  let t : ℝ := 2 * n
  have hσ : σₜ t = (Zₙ n).action := by
    change characterTwistAt Z.V σ χ (t : ℂ) = (Q.determinantPowerLevi Z (n + 1)).action
    rw [Q.determinantPowerLevi_action, Q.normalizedRhoTwist_eq_characterTwist]
    have ht : (t : ℂ) + 2 = 2 * (↑(n + 1) : ℂ) := by
      simp only [t, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, Nat.cast_add,
        Nat.cast_one]
      ring
    rw [ht]
  let := c
  refine Q.oppositePBW_compare hB hconn (Zₙ n) (σₜ t) hσ
    (twist (V := (W)) ((Δ) ^ n)) (E t) (hE t) ?_
  intro D z
  change (W) at z
  have htangent :
      tangentFunctional B D (((Δ) ^ n : GroupLike ℂ B) : B) =
        (t : ℂ) * χ (Q.leviPair.inclusion D) := by
    change tangentFunctional B D (Q.determinantCharacter ^ n) = _
    rw [tangentFunctional_groupLike_pow (Δ), ← Q.determinantTrace_tangent]
    change (n : ℂ) * Q.determinantTrace (Q.leviPair.inclusion D) =
      (t : ℂ) * ((1 / 2 : ℂ) * Q.determinantTrace (Q.leviPair.inclusion D))
    simp only [t, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  have hd := differential_twist (V := (W)) ((Δ) ^ n) D z
  rw [htangent, coactComponent_apply] at hd
  exact hd.trans (hD t D z).symm

end ClassicalFPP.ProperThetaStableParabolic
