import ClassicalFPP.RationalInducedTangentIso
import ClassicalFPP.OppositeInducedLeviUntwist
import ClassicalFPP.ParabolicCompactHermitian
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalTangent

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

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
local notation "J" => Q.oppositeInducedPair (Q.normalizedLevi Z)

set_option maxHeartbeats 410000 in
private theorem oppositePBW_zero_coaction (η : Q.l →ₗ⁅ℂ⁆ Module.End ℂ Z.V) (hη : η = σ) :
    let W₀ := compactLieInducedModule Q.oppositeParabolic (η.comp Q.oppositeLeviProjection)
    ∃ (c₀ : TauCeti.Comodule ℂ B W₀) (e₀ : W₀ ≃ₗ[ℂ] (J).V),
      e₀.toLinearMap.rTensor B ∘ₗ c₀.coact = (J).coact ∘ₗ e₀.toLinearMap ∧
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B)
        (z : compactLieInducedModule Q.oppositeParabolic (η.comp Q.oppositeLeviProjection)),
        ιℂ ((Q.leviPair.inclusion D : Q.l) : 𝔤) • z =
          LinearMap.tensorComponent (tangentFunctional B D) (c₀.coact z) := by
  subst η
  exact RationalInduction.pairModule_tangent_iso Q.oppositeParabolic Q.ambientPair
    Q.oppositePair (Q.inflateOpposite (Q.normalizedLevi Z)) Q.ambient_preservesBracket
    Q.oppositePair_adjoint Q.opposite_inclusion Q.ambient_adjoint_differential
    ((σ).comp Q.oppositeLeviProjection) rfl
    (fun D ↦ ((Q.leviPair.inclusion D : Q.l) : 𝔤)) (DFunLike.congr_fun Q.levi_inclusion)

set_option maxHeartbeats 520000 in
/-- The compact Levi coaction at the normalized parameter transports to
common enveloping coordinates. Its differential agrees at every real
parameter with the restricted action after subtraction of the scalar
twisting character. -/
theorem exists_oppositePBW_fixedCompactLevi :
    ∃ (c : TauCeti.Comodule ℂ B (W)) (E : ∀ t : ℝ, (W) ≃ₗ[ℂ] I t),
      (∀ t a v, E t (a ⊗ₜ[ℂ] v) = inc a • j t v) ∧
      (∃ e : (W) ≃ₗ[ℂ] (J).V,
        e.toLinearMap.rTensor B ∘ₗ c.coact = (J).coact ∘ₗ e.toLinearMap) ∧
      ∀ (t : ℝ) (D : AlgebraicGroupLieAlgebra ℂ B) (z : W),
        let x := Q.leviPair.inclusion D
        (E t).symm (ιℂ (x : 𝔤) • E t z) =
          LinearMap.tensorComponent (tangentFunctional B D) (c.coact z) +
            ((t : ℂ) * χ x) • z := by
  obtain ⟨E, hE, hLie⟩ := Q.exists_oppositePBW_leviUntwist σ χ
  have hσ : σₜ 0 = σ := by
    apply LieHom.ext
    intro x
    apply LinearMap.ext
    intro v
    simp only [characterTwistAt_apply, Complex.ofReal_zero, zero_mul, zero_smul, add_zero]
  obtain ⟨c₀, e₀, he₀, hc₀⟩ := oppositePBW_zero_coaction Q Z (σₜ 0) hσ
  let c := transport c₀ (E 0)
  let _ := c₀
  let _ := c
  refine ⟨c, E, hE, ?_, fun t D z ↦ ?_⟩
  · refine ⟨(E 0).trans e₀, ?_⟩
    have hF : (E 0).toLinearMap.rTensor B ∘ₗ c.coact = c₀.coact ∘ₗ (E 0).toLinearMap :=
      (transportHom c₀ (E 0)).map_coact
    change (e₀.toLinearMap.comp (E 0).toLinearMap).rTensor B ∘ₗ c.coact =
      (J).coact ∘ₗ (e₀.toLinearMap.comp (E 0).toLinearMap)
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, hF, ← LinearMap.comp_assoc, he₀,
      LinearMap.comp_assoc]
  · have h := differential_natural D (transportHom c₀ (E 0)) z
    change LinearMap.tensorComponent (tangentFunctional B D) (c₀.coact (E 0 z)) =
      E 0 (LinearMap.tensorComponent (tangentFunctional B D) (c.coact z)) at h
    dsimp only
    rw [hLie t (Q.leviPair.inclusion D) z, hc₀, h, LinearEquiv.symm_apply_apply]

end ClassicalFPP.ProperThetaStableParabolic
