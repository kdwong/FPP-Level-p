import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.TypeATwoBlockEvaluation
import ClassicalFPP.OriginalParameterAffine
import ClassicalFPP.CompactInductionMaps
import ClassicalFPP.RetainedParabolicCompactInductionNaturality
import ClassicalFPP.RetainedTypeAParabolicOrthogonalTangent

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace ClassicalFPP.MatrixNormalization

open ClassicalFPP.NormalizedParabolic ClassicalFPP.CompactSections

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentSplitSumOrder blockParabolicSecondCountable
attribute [local instance] parabolicChart parabolicLie parabolicComplete parabolicLocallyCompact

private structure NormalizedFamily (Q L W : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W] [Module ℂ W]
    (hCov hK hP hAff : (Q → (L →ₗ⁅ℂ⁆ Module.End ℂ W)) → Prop) where
  action : Q → (L →ₗ⁅ℂ⁆ Module.End ℂ W)
  covariant : hCov action
  compact : hK action
  evaluation : hP action
  affine : hAff action

variable {A D V : Type*} [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [AddCommGroup V] [Module ℂ V]

local notation "e" => Equiv.refl (A ⊕ D)
local notation "Mat" => Matrix (A ⊕ D) (A ⊕ D) ℝ
local notation "m" => typeATwoBlockWeights e
local notation "P" => cocharacterMatrixStabilizer (B := ℝ) m
local notation "T" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -m i))
local notation "K" => typeAGeneralLinearOrthogonalSubgroup (A ⊕ D)
local notation "Skew" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (A ⊕ D) ℝ))
local notation "N" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so A ℝ)) ×
  ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so D ℝ))
local notation "Iₙ" => 𝓘(ℝ, N)
local notation "Iₖ" => 𝓘(ℝ, Skew)
local notation "Iₚ" => 𝓘(ℝ, T)
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "𝔤" => GroupLieAlgebra Iₘ (GL (A ⊕ D) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ P
local notation "L" => typeAParabolicLeviSubgroup m
local notation "M" => ↥((K).comap (L).subtype)
local notation "C" => ↥(P ⊓ K)
local notation "Tₗ" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -m i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : A ⊕ D ↦ -(-m i)))
local notation "Iₗ" => 𝓘(ℝ, Tₗ)
local notation "𝔩" => GroupLieAlgebra Iₗ L
local notation "kₗ" => ((K).comap (L).subtype).subtype
local notation "iₗ" => (parabolicCompactLeviEquiv m).toMulEquiv.toMonoidHom
local notation "iₖ" => Subgroup.inclusion (show P ⊓ K ≤ K from inf_le_right)

local instance actionFamilyLeviChart : ChartedSpace Tₗ L := typeAParabolicLeviChartedSpace m
local instance actionFamilyLeviLie : LieGroup Iₗ ∞ L := lieGroup_typeAParabolicLevi m
local instance actionFamilyCompactLeviChart : ChartedSpace N M := twoBlockLeviCompactChartedSpaceAll e
local instance actionFamilyCompactLeviLie : LieGroup Iₙ ∞ M := lieGroup_twoBlockLeviCompactAll e
local instance actionFamilyCompactLeviCompact : CompactSpace M := compactSpace_twoBlockLeviCompactAll e
local instance actionFamilyIntersectionChart : ChartedSpace N C := twoBlockParabolicCompactChartedSpace e
local instance actionFamilyIntersectionLie : LieGroup Iₙ ∞ C := lieGroup_twoBlockParabolicCompact e
local instance actionFamilyIntersectionCompact : CompactSpace C := compactSpace_twoBlockParabolicCompact e
local instance actionFamilyCompactComplete : CompleteSpace N := FiniteDimensional.complete ℝ _
local instance actionFamilyLeviComplete : CompleteSpace Tₗ := FiniteDimensional.complete ℝ _
local instance actionFamilyModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X
local instance actionFamilyScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

/-- The actual common compact representation, independently of the inducing parameter. -/
def typeATwoBlockCompactPart (j : A ⊕ D) (ρ : Representation ℂ M V) :
    Subrepresentation (coind iₖ (ρ.comp iₗ)) :=
  letI : ChartedSpace Skew K := typeAOrthogonalChartedSpace j
  smoothLocallyFinitePart Iₖ (coind iₖ (ρ.comp iₗ))

private local instance actionFamilyPartGroup (j : A ⊕ D) (ρ : Representation ℂ M V) :
    AddCommGroup (typeATwoBlockCompactPart j ρ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- The original normalized inducing differential through the actual Levi retraction. -/
def typeATwoBlockInducingAction (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ) : (ℂ ⊗[ℝ] 𝔭) →ₗ⁅ℂ⁆ Module.End ℂ V :=
  normalizedParabolicInducingLieAction
    (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
    (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
    (contMDiff_normalizedBlockCharacter e ν) σ

/-- A normalized action family on the original compact representation, characterized by
compact covariance, compact differentiation and parabolic evaluation. -/
abbrev TypeATwoBlockActionFamily (j : A ⊕ D) (ρ : Representation ℂ M V)
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V) :=
  NormalizedFamily ((ℝ × ℝ) →ₗ[ℝ] ℂ) (ℂ ⊗[ℝ] 𝔤)
    (typeATwoBlockCompactPart j ρ).toSubmodule
  (fun action ↦ ∀ ν k X f, (typeATwoBlockCompactPart j ρ).toRepresentation k (action ν X f) =
    action ν (complexifiedGroupAdjoint (I := Iₘ) (K).subtype k X)
      ((typeATwoBlockCompactPart j ρ).toRepresentation k f))
  (fun action ↦
    letI : ChartedSpace Skew K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    ∀ ν (Z : GroupLieAlgebra Iₖ K),
      action ν (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) (K).subtype Z) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Iₖ) (coind iₖ (ρ.comp iₗ))) Z)
  (fun action ↦ ∀ ν (Y : 𝔭) (f : (typeATwoBlockCompactPart j ρ).toSubmodule),
    (action ν (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (P).subtype Y) f).val.val 1 =
      typeATwoBlockInducingAction σ ν (1 ⊗ₜ[ℝ] Y) (f.val.val 1))
  (fun action ↦ ∀ (ν η : (ℝ × ℝ) →ₗ[ℝ] ℂ) (z : ℂ) (X : ℂ ⊗[ℝ] 𝔤),
    action (ν + z • η) X = action ν X + z • (action (ν + η) X - action ν X))

theorem typeATwoBlock_tangentSum_surjective (j : A ⊕ D) :
    letI : ChartedSpace Skew K := typeAOrthogonalChartedSpace j
    letI : LieGroup Iₖ ∞ K := lieGroup_typeAOrthogonal j
    Function.Surjective
      ((LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (P).subtype).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) (K).subtype).toLinearMap) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  have hm := antitone_typeATwoBlockWeights e (fun a d ↦ by
    change (toLex (.inl a) : A ⊕ₗ D) < toLex (.inr d)
    exact Sum.Lex.sep a d)
  exact surjective_typeAParabolicOrthogonal_tangentSum j hm

/-- Choose the original affine normalized family from the existing action-existence theorem. -/
def typeATwoBlockActionFamily (j : A ⊕ D) (ρ : Representation ℂ M V)
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : SmoothCompactCompatibility (IG := Iₗ) (IK := Iₙ) kₗ ρ σ) :
    TypeATwoBlockActionFamily j ρ σ := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  have hid : Function.Injective (LieGroups.homLieDifferential
      (I := Iₘ) (J := Iₘ) (MonoidHom.id (GL (A ⊕ D) ℝ))) := by
    rw [LieGroups.homLieDifferential_id]
    exact Function.injective_id
  have hacts := exists_affine_parameterCompactLieActions
    (EG := Mat) (EB := T) (EP := T) (EK := Skew) (EC := N) (EL := Tₗ) (EM := N)
    P P K le_rfl (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
    (contMDiff_typeAOrthogonal_subtype j) (contMDiff_twoBlockCompactMaps e).2.2
    (typeATwoBlock_tangentSum_surjective j)
    (MonoidHom.id (GL (A ⊕ D) ℝ)) contMDiff_id hid
    (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
    kₗ iₗ (contMDiff_twoBlockCompactMaps e).1 (parabolicCompactLeviEquiv_retraction m) ρ σ h
    (blockLog e) (contMDiff_blockLog e) (blockLog_comp_compact_eq_one e)
  exact ⟨Classical.choose hacts, (Classical.choose_spec hacts).1,
    (Classical.choose_spec hacts).2.1, (Classical.choose_spec hacts).2.2.1,
    (Classical.choose_spec hacts).2.2.2⟩

variable {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The actual inducing-group identification followed by pointwise compact induction. -/
def typeATwoBlockCompactMap (j : A ⊕ D)
    (ρ : Representation ℂ M V) (τ : Representation ℂ M W) :
    Representation.IntertwiningMap ρ τ →ₗ[ℂ]
      Representation.IntertwiningMap (typeATwoBlockCompactPart j ρ).toRepresentation
        (typeATwoBlockCompactPart j τ).toRepresentation := by
  letI := typeAOrthogonalChartedSpace j
  exact
    { toFun := fun F ↦ compactInducedMap (I := Iₖ) iₖ (ρ.comp iₗ) (τ.comp iₗ)
        ⟨F.toLinearMap, fun c ↦ F.isIntertwining' (iₗ c)⟩
      map_add' := fun _ _ ↦ by ext f k; rfl
      map_smul' := fun _ _ ↦ by ext f k; rfl }

@[simp]
theorem typeATwoBlockCompactMap_apply (j : A ⊕ D)
    {ρ : Representation ℂ M V} {τ : Representation ℂ M W}
    (F : Representation.IntertwiningMap ρ τ) (f : (typeATwoBlockCompactPart j ρ).toSubmodule) (k : K) :
    (typeATwoBlockCompactMap j ρ τ F f).val.val k = F (f.val.val k) := rfl

@[simp]
theorem typeATwoBlockCompactMap_id (j : A ⊕ D) (ρ : Representation ℂ M V) :
    typeATwoBlockCompactMap j ρ ρ (Representation.IntertwiningMap.id ρ) =
      Representation.IntertwiningMap.id (typeATwoBlockCompactPart j ρ).toRepresentation := by
  ext f k
  rfl

@[simp]
theorem typeATwoBlockCompactMap_comp (j : A ⊕ D)
    {ρ : Representation ℂ M U} {τ : Representation ℂ M V} {π : Representation ℂ M W}
    (F : Representation.IntertwiningMap τ π) (G : Representation.IntertwiningMap ρ τ) :
    typeATwoBlockCompactMap j ρ π (F.comp G) =
      (typeATwoBlockCompactMap j τ π F).comp (typeATwoBlockCompactMap j ρ τ G) := by
  ext f k
  rfl

theorem typeATwoBlockCompactMap_injective (j : A ⊕ D)
    (ρ : Representation ℂ M V) (τ : Representation ℂ M W)
    (hρ : IsSmoothLocallyFinite (I := Iₙ) ρ) :
    Function.Injective (typeATwoBlockCompactMap j ρ τ) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  intro F G h
  have hC := compactInducedMap_injective (I := Iₖ) iₖ (ρ.comp iₗ) (τ.comp iₗ)
    (typeATwoBlock_evaluation_surjective j ρ hρ) h
  ext v
  exact congrArg (fun Q : Representation.IntertwiningMap (ρ.comp iₗ) (τ.comp iₗ) ↦ Q v) hC

/-- Surjective inducing maps remain surjective on the original common compact realization. -/
theorem typeATwoBlockCompactMap_surjective (j : A ⊕ D)
    {ρ : Representation ℂ M V} {τ : Representation ℂ M W}
    (hρ : IsSmoothLocallyFinite (I := Iₙ) ρ)
    (F : Representation.IntertwiningMap ρ τ) (hF : Function.Surjective F) :
    Function.Surjective (typeATwoBlockCompactMap j ρ τ F) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  have hρC : IsSmoothLocallyFinite (I := Iₙ) (ρ.comp iₗ) :=
    IsSmoothLocallyFinite.comp hρ iₗ (contMDiff_twoBlockCompactMaps e).1
  let FC : Representation.IntertwiningMap (ρ.comp iₗ) (τ.comp iₗ) :=
    ⟨F.toLinearMap, fun c ↦ F.isIntertwining' (iₗ c)⟩
  exact compactInducedMap_surjective (I := Iₖ) iₖ
    (isSemisimpleRepresentation_of_smoothLocallyFinite _ hρC) FC hF

/-- Every Levi intertwiner commutes with every normalized action on the common compact space. -/
theorem TypeATwoBlockActionFamily.intertwines (j : A ⊕ D)
    {ρ : Representation ℂ M V} {τ : Representation ℂ M W}
    {σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ζ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ W}
    (Bρ : TypeATwoBlockActionFamily j ρ σ) (Bτ : TypeATwoBlockActionFamily j τ ζ)
    (F : Representation.IntertwiningMap ρ τ)
    (hF : ∀ X v, F (σ X v) = ζ X (F v)) :
    ∀ ν X v, typeATwoBlockCompactMap j ρ τ F (Bρ.action ν X v) =
      Bτ.action ν X (typeATwoBlockCompactMap j ρ τ F v) := by
  letI := typeAOrthogonalChartedSpace j
  letI := lieGroup_typeAOrthogonal j
  intro ν
  apply parabolicCompactInduction_intertwines_of_evaluation (IK := Iₖ) iₖ iₖ
    (complexifiedGroupAdjoint (I := Iₘ) (K).subtype)
    (LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (P).subtype).toLinearMap
    (LieGroups.homLieDifferential (I := Iₖ) (J := Iₘ) (K).subtype).toLinearMap
    (typeATwoBlock_tangentSum_surjective j)
    (typeATwoBlockInducingAction σ ν).toLinearMap (typeATwoBlockInducingAction ζ ν).toLinearMap
    (Bρ.action ν).toLinearMap (Bτ.action ν).toLinearMap (Bρ.covariant ν) (Bτ.covariant ν)
    (Bρ.compact ν) (Bτ.compact ν) (Bρ.evaluation ν) (Bτ.evaluation ν)
    (typeATwoBlockCompactMap j ρ τ F) F.toLinearMap (fun _ ↦ rfl)
  intro Y v
  exact normalizedParabolicInducingLieAction_intertwines_real
    (typeAParabolicLeviRetraction m) (contMDiff_typeAParabolicLeviRetraction m)
    (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
    (contMDiff_normalizedBlockCharacter e ν) σ ζ F.toLinearMap hF Y v

/-- The three defining compatibility identities determine the entire action family. -/
theorem TypeATwoBlockActionFamily.action_unique (j : A ⊕ D) (ρ : Representation ℂ M V)
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F G : TypeATwoBlockActionFamily j ρ σ) : F.action = G.action := by
  funext ν
  exact LieHom.ext fun X ↦ LinearMap.ext fun v ↦ by
    have h := TypeATwoBlockActionFamily.intertwines (ρ := ρ) (τ := ρ) (σ := σ) (ζ := σ)
      j F G (Representation.IntertwiningMap.id ρ) (fun _ _ ↦ rfl) ν X v
    change F.action ν X v = G.action ν X v at h
    exact h

/-- Functoriality for the constructed action families of the original Levi Harish-Chandra modules. -/
theorem typeATwoBlockActionFamily_intertwines (j : A ⊕ D)
    {ρ : Representation ℂ M V} {τ : Representation ℂ M W}
    {σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ζ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hρ : SmoothCompactCompatibility (IG := Iₗ) (IK := Iₙ) kₗ ρ σ)
    (hτ : SmoothCompactCompatibility (IG := Iₗ) (IK := Iₙ) kₗ τ ζ)
    (F : Representation.IntertwiningMap ρ τ)
    (hF : ∀ X v, F (σ X v) = ζ X (F v)) :
    ∀ ν X v, typeATwoBlockCompactMap j ρ τ F ((typeATwoBlockActionFamily j ρ σ hρ).action ν X v) =
      (typeATwoBlockActionFamily j τ ζ hτ).action ν X (typeATwoBlockCompactMap j ρ τ F v) :=
  TypeATwoBlockActionFamily.intertwines j (typeATwoBlockActionFamily j ρ σ hρ)
    (typeATwoBlockActionFamily j τ ζ hτ) F hF

end ClassicalFPP.MatrixNormalization
