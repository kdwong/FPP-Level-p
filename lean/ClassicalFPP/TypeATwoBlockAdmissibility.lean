import SharedGK.Modules.Basic
import ClassicalFPP.TypeATwoBlockCompactAtlas
import ClassicalFPP.TypeATwoBlockTangentSplit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import ClassicalFPP.RetainedAdmissibleCompactMultiplicity

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace ClassicalFPP.CompactSections

local instance admissibleCoinducedReal (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module ℝ W := Module.restrictScalars ℝ ℂ W
local instance admissibleCoinducedTower (W : Type*) [AddCommGroup W] [Module ℂ W] :
    IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

/-- Frobenius reciprocity transfers admissibility through the actual inducing
group identification, for arbitrary complex coefficient spaces. -/
theorem isAdmissible_compactCoinduced_of_equiv
    {EM HM EK HK M C K V : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [Group M] [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    [Group C] [AddCommGroup V] [Module ℂ V]
    (i : C →* K) (j : M →* K) (e : C ≃* M)
    (hj : ContMDiff IM IK ∞ j) (he : j.comp e.toMonoidHom = i)
    (ρ : Representation ℂ M V) (hρ : IsAdmissible (I := IM) ρ) :
    let S := smoothLocallyFinitePart IK (coind i (ρ.comp e.toMonoidHom))
    let _ : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
    IsAdmissible (I := IK) S.toRepresentation := by
  intro S _ τ hτ _
  let R : Representation ℂ M τ := τ.ρ.comp j
  letI : Module.Finite ℂ (Representation.IntertwiningMap R ρ) :=
    hρ.finite_intertwiningMap inferInstance R (hτ.comp j hj)
  let F := smoothCompactCoinducedIntertwiningEquiv i τ.ρ (ρ.comp e.toMonoidHom)
    inferInstance hτ
  let T : (Representation.IntertwiningMap (τ.ρ.comp i) (ρ.comp e.toMonoidHom)) →ₗ[ℂ]
      Representation.IntertwiningMap R ρ :=
    { toFun := fun f ↦ ⟨f.toLinearMap, fun m ↦ by
        ext u
        obtain ⟨c, rfl⟩ := e.surjective m
        have hc : j (e c) = i c := DFunLike.congr_fun he c
        change f (τ.ρ (j (e c)) u) = ρ (e c) (f u)
        rw [hc]
        exact f.isIntertwining (τ.ρ.comp i) (ρ.comp e.toMonoidHom) c u⟩
      map_add' := fun f g ↦ by ext u; rfl
      map_smul' := fun c f ↦ by ext u; rfl }
  have hT : Function.Injective T := by
    intro f g hfg
    ext u
    exact congrArg (fun f : Representation.IntertwiningMap R ρ ↦ f u) hfg
  exact Module.Finite.of_injective (T.comp F.toLinearMap) (hT.comp F.injective)

end ClassicalFPP.CompactSections

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] LieRing.ofAssociativeRing tangentSplitSumOrder

variable {A D V : Type*} [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [AddCommGroup V] [Module ℂ V]

local notation "e₀" => Equiv.refl (A ⊕ D)
local notation "m" => typeATwoBlockWeights e₀
local notation "P" => cocharacterMatrixStabilizer (B := ℝ) m
local notation "L" => typeAParabolicLeviSubgroup m
local notation "K" => typeAGeneralLinearOrthogonalSubgroup (A ⊕ D)
local notation "M" => ↥((K).comap (L).subtype)
local notation "N" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so A ℝ)) ×
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so D ℝ))
local notation "Vₖ" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (A ⊕ D) ℝ))
local notation "Iₙ" => 𝓘(ℝ, N)
local notation "Iₖ" => 𝓘(ℝ, Vₖ)

local instance twoBlockAdmissibleCompactChart : ChartedSpace N M := twoBlockLeviCompactChartedSpaceAll e₀
local instance twoBlockAdmissibleCompactLie : LieGroup Iₙ ∞ M := lieGroup_twoBlockLeviCompactAll e₀

/-- Admissibility of the original compact Levi coefficients implies
admissibility of the original common compact realization. -/
theorem isAdmissible_typeATwoBlockCompactInduction (j : A ⊕ D) :
    letI : ChartedSpace Vₖ K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    ∀ (ρ : Representation ℂ M V), IsAdmissible (I := Iₙ) ρ →
      let S := smoothLocallyFinitePart Iₖ (coind
        (Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right))
        (ρ.comp (parabolicCompactLeviEquiv m).toMulEquiv.toMonoidHom))
      let _ : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
      IsAdmissible (I := Iₖ) S.toRepresentation := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  intro ρ hρ S _
  apply ClassicalFPP.CompactSections.isAdmissible_compactCoinduced_of_equiv
    (Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right))
    ((L).subtype.subgroupComap K) (parabolicCompactLeviEquiv m).toMulEquiv
    _ (parabolicCompactLeviEquiv_compact m) ρ hρ
  exact TauCeti.Lie.contMDiff_of_continuous_monoidHom ((L).subtype.subgroupComap K)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

end ClassicalFPP.MatrixNormalization
