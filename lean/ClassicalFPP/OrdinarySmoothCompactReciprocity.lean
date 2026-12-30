import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryOuterCompactTangent
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.SmoothLocallyFiniteFrobenius

/-! Evaluation-preserving comparison of ordinary and smooth compact multiplicities. -/

noncomputable section

open LieAlgebra Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Manifold

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option diagnostics true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "β" => (N).parabolicData.compact.coordinate

/-- The ordinary and smooth compact multiplicities are identified by their
evaluations in the same inducing representation. The point homomorphism
of the compact inducing group must separate its coordinate functions. -/
theorem outer_exists_smoothCompactHomEquiv
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    {E H K M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [Group M]
    (i : M →* K) (ε : M →* WithConv (O →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily (fun m ↦ (ε m).ofConv))
    {U : Type u} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    (c : TauCeti.Comodule ℂ A U) (μ : Representation ℂ K U)
    (hU : Module.Finite ℂ U) (hμ : IsSmoothFiniteRepresentation (I := I) hU μ)
    (hc : (pointRepresentation (corestrictRationalComodule (β).toCoalgHom c)).comp ε = μ.comp i) :
    let X := J.data.ordinaryFrom Z ν
    let σ := (pointRepresentation Z.coaction).comp ε
    let S := smoothLocallyFinitePart I (coind i σ)
    letI := c
    letI := X.coaction
    letI : Module ℝ Z.V := Module.restrictScalars ℝ ℂ Z.V
    letI : IsScalarTower ℝ ℂ Z.V := IsScalarTower.restrictScalars ℝ ℂ Z.V
    ∃ F : TauCeti.Comodule.Hom ℂ A U X.V ≃ₗ[ℂ] μ.IntertwiningMap S.toRepresentation,
      ∀ f u, (F f u).val.val 1 =
        (N).parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z (f u) := by
  intro X σ S
  let _ := c
  let _ := X.coaction
  let _ : Module ℝ Z.V := Module.restrictScalars ℝ ℂ Z.V
  let _ : IsScalarTower ℝ ℂ Z.V := IsScalarTower.restrictScalars ℝ ℂ Z.V
  let cO := corestrictRationalComodule (β).toCoalgHom c
  let _ := cO
  let _ := Z.coaction
  let hE := J.outer_exists_evaluationEquiv hA hspan Z ν c
  let e := hE.choose
  let he := hE.choose_spec
  let R := restrictionHomEquiv ε hε cO Z.coaction
  have h : (pointRepresentation cO).comp ε = μ.comp i := hc
  let eqHom : IntertwiningMap ((pointRepresentation cO).comp ε) σ ≃ₗ[ℂ]
      IntertwiningMap (μ.comp i) σ :=
    { toFun := fun g ↦ ⟨g.toLinearMap, by rw [← h]; exact g.isIntertwining'⟩
      invFun := fun g ↦ ⟨g.toLinearMap, by rw [h]; exact g.isIntertwining'⟩
      left_inv := fun g ↦ IntertwiningMap.ext rfl
      right_inv := fun g ↦ IntertwiningMap.ext rfl
      map_add' := fun _ _ ↦ IntertwiningMap.ext rfl
      map_smul' := fun _ _ ↦ IntertwiningMap.ext rfl }
  let F := CompactSections.smoothLocallyFiniteFrobenius I i μ σ hU hμ
  let G := e.trans (R.trans (eqHom.trans F.symm))
  refine ⟨G, ?_⟩
  intro f u
  let w := eqHom (R (e f))
  have hF := CompactSections.smoothLocallyFiniteFrobenius_apply I i μ σ hU hμ (F.symm w) u
  have hEval : (F (F.symm w)) u = w u :=
    congrArg (fun e : IntertwiningMap (μ.comp i) σ ↦ e u) (F.apply_symm_apply w)
  exact hF.symm.trans (hEval.trans (he f u))

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
