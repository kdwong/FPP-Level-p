import ClassicalFPP.OppositePBWFixedCompactLevi
import ClassicalFPP.DeterminantTwistInfinitesimalCharacter
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.SectionFourPairDeterminantCharacter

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
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (Z : GKModule.{v} Q.leviPair)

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
local notation "Gₙ" => fun n : ℕ ↦ compactLieInducedGenerator Q.oppositeParabolic
  (LieHom.comp (GKModule.action (Zₙ n)) Q.oppositeLeviProjection)
local notation "Δ" => GroupLike.mk Q.determinantCharacter Q.determinantCharacter_groupLike

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hB : AlgebraicPointsSeparate B) (hconn : ∀ a : B, a * a = a → a = 0 ∨ a = 1)

include hB hconn in
set_option maxHeartbeats 700000 in
/-- At each nonnegative even parameter, the fixed rational action tensored
with the corresponding determinant power gives the actual compact Levi
action on opposite induction. The equivalence is the one determined by
the enveloping coordinates and the inducing generators. -/
theorem oppositePBW_integralCompactLeviComparison
    (c : TauCeti.Comodule ℂ B (W)) (E : ∀ t : ℝ, (W) ≃ₗ[ℂ] I t)
    (hE : ∀ t a v, E t (a ⊗ₜ[ℂ] v) = inc a • j t v)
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
      (∀ a v, e (a ⊗ₜ[ℂ] v) = inc a • Gₙ n v) ∧
      (∀ x z, e ((E t).symm (ιℂ x • E t z)) = (Xₙ n).action x (e z)) ∧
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
  have hcast (η : Q.l →ₗ⁅ℂ⁆ Module.End ℂ Z.V) (hη : η = (Zₙ n).action) :
      let dη := η.comp Q.oppositeLeviProjection
      let Vη := compactLieInducedModule Q.oppositeParabolic dη
      ∃ e : Vη ≃ₗ[ℂ] (Xₙ n).V,
        (∀ a v, e (inc a • compactLieInducedGenerator Q.oppositeParabolic dη v) =
          inc a • Gₙ n v) ∧
        ∀ x z, e (ιℂ x • z) = (Xₙ n).action x (e z) := by
    subst η
    exact ⟨LinearEquiv.refl ℂ _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨e₀, he₀, heAction⟩ := hcast (σₜ t) hσ
  let e := (E t).trans e₀
  refine ⟨e, ?_, ?_, ?_⟩
  · intro a v
    change e₀ (E t (a ⊗ₜ[ℂ] v)) = _
    rw [hE, he₀]
  · intro x z
    change e₀ (E t ((E t).symm (ιℂ x • E t z))) = (Xₙ n).action x (e₀ (E t z))
    simpa only [LinearEquiv.apply_symm_apply] using heAction x (E t z)
  let _ := c
  have htwist (D : AlgebraicGroupLieAlgebra ℂ B) (z : W) :
      LinearMap.tensorComponent (tangentFunctional B D) ((twist (V := (W)) ((Δ) ^ n)).coact z) =
        LinearMap.tensorComponent (tangentFunctional B D) (c.coact z) +
          tangentFunctional B D (((Δ) ^ n : GroupLike ℂ B) : B) • z :=
    differential_twist ((Δ) ^ n) D z
  let cₙ := twist (V := (W)) ((Δ) ^ n)
  have htangent (D : AlgebraicGroupLieAlgebra ℂ B) :
      tangentFunctional B D (((Δ) ^ n : GroupLike ℂ B) : B) =
        (t : ℂ) * χ (Q.leviPair.inclusion D) := by
    change tangentFunctional B D (Q.determinantCharacter ^ n) = _
    rw [ClassicalFPP.SectionFour.tangentFunctional_groupLike_pow (Δ), ← Q.determinantTrace_tangent]
    change (n : ℂ) * Q.determinantTrace (Q.leviPair.inclusion D) =
      (t : ℂ) * ((1 / 2 : ℂ) * Q.determinantTrace (Q.leviPair.inclusion D))
    simp only [t, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (z : W) :
      LinearMap.tensorComponent (tangentFunctional B D) (cₙ.coact z) =
      (E t).symm (ιℂ (Q.leviPair.inclusion D : 𝔤) • E t z) := by
    rw [htwist, htangent, hD t D z]
  let _ := cₙ
  let _ := (Xₙ n).coaction
  apply colinear_of_lieIntertwining_of_connected hB hconn
  intro D z
  have hinc : ((Q.leviPair.inclusion D : Q.l) : 𝔤) = Q.ambientPair.inclusion D :=
    DFunLike.congr_fun Q.levi_inclusion D
  change e (LinearMap.tensorComponent (tangentFunctional B D) (cₙ.coact z)) =
    LinearMap.tensorComponent (tangentFunctional B D) ((Xₙ n).coact (e z))
  rw [hd]
  change e₀ (E t ((E t).symm (ιℂ (Q.leviPair.inclusion D : 𝔤) • E t z))) = _
  rw [LinearEquiv.apply_symm_apply, heAction, hinc]
  exact LinearMap.congr_fun ((Xₙ n).differential D) (e z)

end ClassicalFPP.ProperThetaStableParabolic
