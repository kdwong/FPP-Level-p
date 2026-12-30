import ClassicalFPP.OrdinarySmoothLieEvaluation
import ClassicalFPP.OrdinarySmoothCompactReciprocity
import ClassicalFPP.SectionFourCentralSignFunctionalLift

/-! Transfer of a detecting tensor to the smooth compact realization. -/

noncomputable section

open LieAlgebra Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct Manifold

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V
private local instance partGroup
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IK : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V) :
    AddCommGroup (smoothLocallyFinitePart IK ρ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

universe u
variable {A₀ B O Q₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing Q₀] [HopfAlgebra ℂ Q₀] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C₀ : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C₀ alpha} (J : InductionGeometry G O Q₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.outer
local notation "p" => (N).parabolicData.parabolic
local notation "β" => (N).parabolicData.compact.coordinate
local notation "νSpace" => Module.Dual ℂ G.splitSpace
local notation "χ" => J.data.outerSplit.character

/-- If the comparisons of compact restriction and normalized tangent
actions hold, the same detecting tensor works in the fixed smooth
compact realization. One compact embedding realizes the given
inducing evaluation for every parameter and every nonzero increment. -/
theorem detectsInSmoothCompact_of_matchedTensorAction
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} J.leviPair) (ν₀ : νSpace)
    {E H K C gP U M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (IK : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [Group C] [AddCommGroup gP] [Module ℝ gP] [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup M] [Module ℂ M]
    (iK : C →* K) (ε : C →* WithConv (O →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv))
    (c : TauCeti.Comodule ℂ A U) (μ : Representation ℂ K U)
    (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ)
    (hiK : (pointRepresentation (corestrictRationalComodule (β).toCoalgHom c)).comp ε = μ.comp iK)
    (α : Representation ℂ K g)
    (a : gP →ₗ[ℝ] g₀) (b : GroupLieAlgebra IK K →ₗ[ℝ] g₀)
    (ap : gP → p) (bp : GroupLieAlgebra IK K → AlgebraicGroupLieAlgebra ℂ A)
    (hap : ∀ Y, (1 : ℂ) ⊗ₜ[ℝ] a Y = (ap Y).val)
    (hbp : ∀ V, (1 : ℂ) ⊗ₜ[ℝ] b V = P.inclusion (bp V))
    (hs : Function.Surjective (a.coprod b))
    (δ : νSpace → (ℂ ⊗[ℝ] gP) →ₗ[ℂ] Module.End ℂ Z.V)
    (hδ : ∀ (ν : νSpace) (Y : gP) (z : Z.V), δ ν (1 ⊗ₜ[ℝ] Y) z =
      Z.action ((N).parabolicData.projection (ap Y)) z +
        ((N).halfDensity.differential (ap Y) + (χ ν).differential (ap Y)) • z)
    (hc : ∀ V (u : U), finiteRepresentationDifferential inferInstance μ hμ V u =
      (letI := c; TauCeti.Comodule.coactComponent (tangentFunctional A (bp V)) u))
    (Γ : νSpace → g →ₗ[ℂ] Module.End ℂ
      (smoothLocallyFinitePart IK (coind iK ((pointRepresentation Z.coaction).comp ε))).toSubmodule)
    (hΓ : ∀ ν, CompactSections.IsCompactInducedLieAction
      (IK := IK) iK ((pointRepresentation Z.coaction).comp ε) α a b (δ ν) (Γ ν))
    (F : U →ₗ[ℂ] Z.V) (z : νSpace) (i : M →ₗ[ℂ] g) (ℓ : Module.Dual ℂ Z.V) (x : M ⊗[ℂ] U)
    (hdet : J.DetectsByMatchedTensorAction Z c F z i ℓ x) :
    let S := smoothLocallyFinitePart IK (coind iK ((pointRepresentation Z.coaction).comp ε))
    let ev : S.toSubmodule →ₗ[ℂ] Z.V :=
      { toFun := fun v ↦ v.val.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ∃ j : μ.IntertwiningMap S.toRepresentation,
      (∀ u, ev (j u) = F u) ∧
      ∀ (ν : νSpace) (v : ℂ), v ≠ 0 →
        (ordinaryEvaluatedLieAction i ev (Γ (ν + v • z)) ℓ j.toLinearMap -
          ordinaryEvaluatedLieAction i ev (Γ ν) ℓ j.toLinearMap) x ≠ 0 := by
  intro S ev
  let X (ν : νSpace) := J.data.ordinaryFrom Z ν
  let e (ν : νSpace) := (N).parameterEvaluation P.preservesBracket (χ ν) Z
  obtain ⟨f, hf, hd⟩ := hdet
  let _ := c
  let ff (ν : νSpace) : letI := (X ν).coaction; TauCeti.Comodule.Hom ℂ A U (X ν).V := by
    let _ := (X ν).coaction
    exact ⟨f ν, (hf ν).1⟩
  obtain ⟨H, hH⟩ :=
    J.outer_exists_smoothCompactHomEquiv hA hspan Z ν₀ IK iK ε hε c μ inferInstance hμ hiK
  let j : μ.IntertwiningMap S.toRepresentation := H (ff ν₀)
  have hj (u : U) : ev (j u) = F u :=
    (hH (ff ν₀) u).trans (LinearMap.congr_fun (hf ν₀).2 u)
  have ht (ν : νSpace) : ordinaryEvaluatedLieAction i (e ν) (X ν).action.toLinearMap ℓ (f ν) =
      ordinaryEvaluatedLieAction i ev (Γ ν) ℓ j.toLinearMap := by
    apply TensorProduct.ext'
    intro Y u
    change ℓ (e ν ((X ν).action (i Y) (f ν u))) = ℓ (ev (Γ ν (i Y) (j u)))
    apply congrArg ℓ
    exact (N).parameterEvaluation_eq_smoothCompactLieEvaluation
      (χ ν) Z iK ((pointRepresentation Z.coaction).comp ε) μ hμ α a b ap bp hap hbp hs
      (δ ν) (hδ ν) c hc (Γ ν) (hΓ ν) j (ff ν)
      (fun u ↦ (LinearMap.congr_fun (hf ν).2 u).trans (hj u).symm) (i Y) u
  refine ⟨j, hj, fun ν v hv ↦ ?_⟩
  rw [← ht, ← ht]
  exact hd ν v hv

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
