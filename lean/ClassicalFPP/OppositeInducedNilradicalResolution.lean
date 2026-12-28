import ClassicalFPP.OppositeInducedCompactFreeness
import ClassicalFPP.AbsoluteFreeCohomology
import ClassicalFPP.LieRestrictionInduction

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.u.incl
local notation "H" => Q.oppositeParabolic

private theorem oppositeInclusion :
    (H).incl.comp Q.oppositePair.inclusion = Q.ambientPair.inclusion := by
  ext D
  exact DFunLike.congr_fun Q.levi_inclusion D

private abbrev oppositeRestriction (X : Representations.{u} Q.ambientPair) :
    Representations.{u} Q.oppositePair :=
  (Representations.restrictLieFunctor (H).incl Q.oppositeInclusion Q.oppositePair_adjoint).obj X

/-- Induce the restriction of an ambient coefficient to the opposite
parabolic, retaining the original action of its nilradical. -/
abbrev oppositeInducedResolutionTerm (X : Representations.{u} Q.ambientPair) :
    Representations.{u} Q.ambientPair :=
  RationalInduction.pairModule H Q.ambientPair Q.oppositePair (Q.oppositeRestriction X)
    Q.ambient_preservesBracket Q.oppositePair_adjoint Q.oppositeInclusion
    Q.ambient_adjoint_differential

/-- The evaluation morphism onto the original ambient coefficient is
surjective, since its composite with the inducing generator is the identity. -/
theorem exists_oppositeInducedResolutionSurjection (X : Representations.{u} Q.ambientPair) :
    ∃ q : Q.oppositeInducedResolutionTerm X ⟶ X,
      Function.Surjective (Representations.linearMap q) := by
  obtain ⟨q, hq⟩ := RationalInduction.exists_pairInducedLift H Q.ambientPair Q.oppositePair
    (Q.oppositeRestriction X) Q.ambient_preservesBracket Q.oppositePair_adjoint
    Q.oppositeInclusion Q.ambient_adjoint_differential X (LinearMap.id : Module.End ℂ X.V)
    (fun _ _ ↦ rfl) (by
      have h : (Q.oppositeRestriction X).coact = X.coact :=
        Representations.restrictLieFunctor_coact (H).incl Q.oppositeInclusion Q.oppositePair_adjoint X
      erw [h, LinearMap.rTensor_id, LinearMap.id_comp])
  exact ⟨q, fun v ↦ ⟨compactLieInducedGenerator H (Q.oppositeRestriction X).action v, hq v⟩⟩

/-- The adjoint trace of the positive nilradical is zero. -/
theorem positiveRadical_ad_trace_eq_zero (x : Q.u) :
    LinearMap.trace ℂ Q.u (LieAlgebra.ad ℂ Q.u x) = 0 := by
  let j : Q.u →ₗ⁅ℂ⁆ Q.q := LieSubalgebra.inclusion Q.radical_le_parabolic
  have h : LieAlgebra.ad ℂ Q.u x = Q.radicalAction (j x) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact (Q.radical_lie (j x) y).symm
  rw [h, Q.trace_radicalAction_eq_zero (j x) x.property]

/-- An opposite induced resolution term has vanishing full nilradical
cohomology below the dimension of the positive nilradical. -/
theorem oppositeInducedResolutionTerm_cochains_exact (X : Representations.{u} Q.ambientPair) :
    let Y := Q.oppositeInducedResolutionTerm X
    let ρ := (Y.action.comp Q.u.incl).toLinearMap
    let b := (LieAlgebra.ad ℂ Q.u).toLinearMap
    (∀ n, n + 1 < Module.finrank ℂ Q.u →
      Function.Exact (differential ρ b n) (differential ρ b (n + 1))) ∧
    (0 < Module.finrank ℂ Q.u → Function.Injective (differential ρ b 0)) := by
  dsimp only
  let V := compactLieInducedModule H (Q.oppositeRestriction X).action
  letI : Module (U Q.u) V := Module.compHom V (inc).toRingHom
  letI : IsScalarTower ℂ (U Q.u) V := IsScalarTower.of_algebraMap_smul (by
    intro c v
    change inc (algebraMap ℂ (U Q.u) c) • v = c • v
    rw [AlgHom.commutes, algebraMap_smul])
  letI : Module.Free (U Q.u) V :=
    compactLieInduced_free_of_complement H Q.u Q.isCompl_radical_oppositeParabolic
      (Q.oppositeRestriction X).action (AlgHom.id ℂ (U Q.u)) (by
        change Module.Free (U Q.u) (U Q.u)
        infer_instance)
  let ι := (UniversalEnvelopingAlgebra.ι ℂ : Q.u →ₗ⁅ℂ⁆ U Q.u)
  have hρ : ((Q.oppositeInducedResolutionTerm X).action.comp Q.u.incl).toLinearMap =
      (Algebra.lsmul ℂ ℂ V).toLinearMap.comp ι.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    let v₀ : V := v
    change UniversalEnvelopingAlgebra.ι ℂ (Q.u.incl x) • v₀ = inc (ι x) • v₀
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
  rw [hρ]
  exact ⟨absoluteCochain_exact_of_free (V := V) Q.positiveRadical_ad_trace_eq_zero,
    absoluteCochain_zero_injective_of_free (V := V) Q.positiveRadical_ad_trace_eq_zero⟩

end ClassicalFPP.ProperThetaStableParabolic
