import ClassicalFPP.RationalInjectives
import ClassicalFPP.RationalCoinduction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.PairModule

universe a g v

variable {A : Type a} {𝔤 : Type g} [CommRing A] [Bialgebra ℂ A]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {P : AlgebraicPair A 𝔤}

private structure InjectiveEmbedding (X : PairModule.{max a g v} P) where
  I : PairModule.{max a g v} P
  i : X.V →ₗ[ℂ] I.V
  injectiveObject : I.IsInjective
  intertwines : X.Intertwines I i
  injectiveMap : Function.Injective i

private def chosenEmbedding (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (X : PairModule.{max a g v} P) : InjectiveEmbedding X :=
  Classical.choice (by
    obtain ⟨I, i, hI, h, hi⟩ := exists_injective_embedding.{a, g, v} hP X
    exact ⟨⟨I, i, hI, h, hi⟩⟩)

private abbrev InjectiveEmbedding.image {X : PairModule.{max a g v} P} (E : InjectiveEmbedding X) :
    E.I.StableSubmodule :=
  stableImage E.intertwines

private abbrev InjectiveEmbedding.cokernel {X : PairModule.{max a g v} P} (E : InjectiveEmbedding X) :
    PairModule.{max a g v} P :=
  E.image.quotientPairModule

/-- An injective resolution obtained by embedding each successive cokernel
into an injective pair module. -/
def algebraicInjectiveResolution (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (X : PairModule.{max a g v} P) : InjectiveResolution X := by
  let C : ℕ → PairModule.{max a g v} P :=
    Nat.rec X (fun _ Y ↦ (chosenEmbedding.{a, g, v} hP Y).cokernel)
  let E (n : ℕ) := chosenEmbedding.{a, g, v} hP (C n)
  let d (n : ℕ) : (E n).I.V →ₗ[ℂ] (E (n + 1)).I.V :=
    (E (n + 1)).i.comp (E n).image.projection
  have hker (n : ℕ) : LinearMap.ker (d n) = LinearMap.range (E n).i := by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr (E (n + 1)).injectiveMap)]
    let _ := (E n).I.coaction
    let _ := (C n).coaction
    change LinearMap.ker (E n).image.carrier.carrier.mkQ = _
    rw [Submodule.ker_mkQ]
    exact TauCeti.Comodule.Hom.range_toSubmodule (toComoduleHom (E n).intertwines)
  have hrange (n : ℕ) : LinearMap.range (d n) = LinearMap.range (E (n + 1)).i := by
    apply LinearMap.range_comp_of_range_eq_top
    let _ := (E n).I.coaction
    exact (E n).image.carrier.carrier.range_mkQ
  exact
    { term := fun n ↦ (E n).I
      d := d
      intertwines := fun n ↦ intertwines_comp (E (n + 1)).intertwines (E n).image.projection_intertwines
      square_zero := fun n ↦ LinearMap.range_le_ker_iff.mp ((hrange n).trans (hker (n + 1)).symm).le
      augmentation := (E 0).i
      augmentation_intertwines := (E 0).intertwines
      augmentation_injective := (E 0).injectiveMap
      exact_zero := (hker 0).symm
      exact_succ := fun n ↦ (hrange n).trans (hker (n + 1)).symm
      injective := fun n ↦ (E n).injectiveObject }

end ClassicalFPP.PairModule

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (Z : PairModule.{max a g v} Q.leviPair)

/-- The normalized cohomologically induced module admits an algebraic
construction in every degree. -/
theorem exists_isCohomologicallyInduced (n : ℕ) :
    ∃ X : PairModule.{max a g v} P.algebraicPair, Q.IsCohomologicallyInduced n Z X :=
  Q.exists_isCohomologicallyInduced_of_resolution.{a, g, v} Z
    ((Q.normalizedCoinduced.{a, g, v} Z).algebraicInjectiveResolution.{a, g, v} Q.ambient_preservesBracket) n

end ClassicalFPP.ProperThetaStableParabolic

