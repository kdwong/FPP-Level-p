import SharedGK.Modules.Basic
import ClassicalFPP.OrdinarySmoothLieEquivalence
import ClassicalFPP.OrdinaryInductionEvaluation

/-! Compatibility of the normalized parabolic action with smooth evaluation. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP.CompactSections Langlands.RealCoveringGroups Representation WithConv
open scoped ContDiff Manifold

namespace ClassicalFPP.CartanPair

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable {D G EG HG V : Type} [Group D] [Group G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace G] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

variable
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} M)
    {K : Type} [Group K] (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (p : D →* G) (k : K →* G) (σ : Representation ℂ D V) (a : Z.V →ₗ[ℂ] V)
    (Γ : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] Module.End ℂ
      (smoothCompactFiniteSections (IG := IG) p k σ).toSubmodule)


/-- Suppose that it suffices to compare derivatives at the identity
in the given parabolic directions. A comparison on the inducing
coefficient then gives a comparison on the entire induced module. -/
theorem normalizedLieEquivalence_of_parabolic
    (h : HasNormalizedSectionEquivalence (IG := IG) P M N χ Z ε p k σ a)
    {ι : Type} (d : ι → ℂ ⊗[ℝ] g₀) (i : ι → N.parabolicData.parabolic)
    (hi : ∀ Y, d Y = (i Y).val)
    (Δ : ι → Module.End ℂ (smoothCompactFiniteSections (IG := IG) p k σ).toSubmodule)
    (hD : ∀ Y (f : (smoothCompactFiniteSections (IG := IG) p k σ).toSubmodule) (v : Z.V),
      f.val.val 1 = a v → (Δ Y f).val.val 1 =
        a (Z.action (N.parabolicData.projection (i Y)) v +
          (N.halfDensity.differential (i Y) + χ.differential (i Y)) • v))
    (hc :
      let X := (N.parameterFunctor χ P.preservesBracket).obj Z
      let π : Representation ℂ K X.V := (pointRepresentation X.coaction).comp ε
      let W := smoothCompactFiniteSections (IG := IG) p k σ
      ∀ j : π.IntertwiningMap W.toRepresentation,
        (∀ Y z, (j (X.action (d Y) z)).val.val 1 = (Δ Y (j z)).val.val 1) →
        ∀ Y z, j (X.action Y z) = Γ Y (j z)) :
    HasNormalizedLieEquivalence (IG := IG) P M N χ Z ε p k σ a Γ := by
  refine normalizedLieEquivalence_of_evaluation (IG := IG) P M N χ Z ε p k σ a Γ h ?_
  intro X π W j hj
  refine hc j ?_
  intro Y z
  let ev := N.parameterEvaluation P.preservesBracket χ Z
  have he := N.parameterEvaluation_action P.preservesBracket χ Z (i Y) z
  have h₁ := hD Y (j z) (ev z) (hj z)
  exact (hj (X.action (d Y) z)).trans
    ((congrArg (fun u ↦ a (ev (X.action u z))) (hi Y)).trans ((congrArg a he).trans h₁.symm))

end ClassicalFPP.CartanPair
