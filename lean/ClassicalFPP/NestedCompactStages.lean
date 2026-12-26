import ClassicalFPP.NestedBlockCompactAtlas
import ClassicalFPP.NestedLeviStage
import ClassicalFPP.CompactInductionTransitivity
import ClassicalFPP.CompactDifferentialIntertwining

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

-- Exclude these large signatures from optional library-suggestion statistics.
-- The documented nameDenyListExt mechanism leaves proof checking unchanged.
run_cmd Lean.modifyEnv fun env ↦
  (["nestedCompactTransitivity_apply", "nestedCompactTransitivity_symm_apply",
    "nestedCompactTransitivity_differential"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.CompactSections
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing


variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "n[" e "," f "]" => nestedBlockWeights (e) (f)
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "K[" X "]" => typeAGeneralLinearOrthogonalSubgroup (X)
local notation "M[" e "]" => ((K[J]).comap (L[e]).subtype)
local notation "D[" e "," f "]" => matrixParabolicInLevi m[e] n[e,f]
local notation "C[" e "," f "]" => ↥(nestedBlockCompact (e) (f))
local notation "S[" X "]" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (X) ℝ))
local notation "I_K" => 𝓘(ℝ, S[J])
local notation "I_M" => 𝓘(ℝ, S[A] × S[D])
local notation "I_C" => 𝓘(ℝ, S[A] × (S[B] × S[C]))

private theorem fineCompact_mem_outerLevi (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (c : C[e,f]) : c.val ∈ L[e] :=
  (parabolicCompactLeviEquiv m[e]
    ⟨c.val, ⟨nestedBlockFlag_le_outer e f c.property.1, c.property.2⟩⟩).val.property

/-- The intermediate parabolic compact intersection is the original fine compact subgroup. -/
def nestedLeviCompactEquiv (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    C[e,f] ≃ₜ* ↥(D[e,f] ⊓ M[e]) where
  toFun c := ⟨⟨c.val, fineCompact_mem_outerLevi e f c⟩, ⟨c.property.1, c.property.2⟩⟩
  invFun c := ⟨c.val.val, ⟨c.property.1, c.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem nestedLeviCompactEquiv_coe (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (c : C[e,f]) :
    (nestedLeviCompactEquiv e f c).val.val = c.val := rfl

/-- The original fine compact inclusion into the original outer compact Levi. -/
def nestedCompactStageInclusion (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : C[e,f] →* M[e] :=
  { toFun := fun c ↦ ⟨⟨c.val, fineCompact_mem_outerLevi e f c⟩, c.property.2⟩
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }

theorem nestedCompactStageInclusion_comp (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ((L[e]).subtype.subgroupComap K[J]).comp (nestedCompactStageInclusion e f) =
      Subgroup.inclusion (show nestedBlockCompact e f ≤ K[J] from inf_le_right) := rfl

theorem nestedLeviCompactEquiv_projection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (nestedLeviStageProjection e f).comp (nestedBlockCompactInclusion e f) =
      (Subgroup.inclusion (show D[e,f] ⊓ M[e] ≤ D[e,f] from inf_le_left)).comp
        (nestedLeviCompactEquiv e f).toMulEquiv.toMonoidHom := by
  apply MonoidHom.ext
  intro c
  apply Subtype.ext
  exact DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m[e])
    (nestedCompactStageInclusion e f c).val

private local instance stageOrthogonalChart {X : Type*} [Fintype X] [DecidableEq X] :
    ChartedSpace S[X] K[X] := orthogonalChartedSpaceAll

private local instance stageOrthogonalLie {X : Type*} [Fintype X] [DecidableEq X] :
    LieGroup 𝓘(ℝ, S[X]) ∞ K[X] := lieGroup_orthogonalAll

attribute [local instance] twoBlockLeviCompactChartedSpaceAll lieGroup_twoBlockLeviCompactAll
  nestedBlockCompactChartedSpace lieGroup_nestedBlockCompact

theorem contMDiff_nestedCompactStageMaps (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_C I_M ∞ (nestedCompactStageInclusion e f) ∧
      ContMDiff I_M I_K ∞ ((L[e]).subtype.subgroupComap K[J]) :=
  ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom (nestedCompactStageInclusion e f)
      ((continuous_subtype_val.subtype_mk _).subtype_mk _),
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ((L[e]).subtype.subgroupComap K[J])
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩

private local instance stagePartGroup
    {E H G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X) :
    AddCommGroup (smoothLocallyFinitePart I ρ).toSubmodule := Submodule.addCommGroup _

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "i[" e "," f "]" => nestedCompactStageInclusion (e) (f)
local notation "j[" e "]" => (L[e]).subtype.subgroupComap K[J]
local notation "k[" e "," f "]" => Subgroup.inclusion
  (show nestedBlockCompact (e) (f) ≤ K[J] from inf_le_right)
local notation "T[" e "," f "," ρ "]" => smoothLocallyFinitePart I_M (coind i[e,f] (ρ))
local notation "U[" e "," f "," ρ "]" => smoothLocallyFinitePart I_K
  (coind j[e] (T[e,f,ρ]).toRepresentation)
local notation "W[" e "," f "," ρ "]" => smoothLocallyFinitePart I_K (coind k[e,f] (ρ))

/-- Transitivity for the original fine compact subgroup, outer compact Levi and full orthogonal group. -/
def nestedCompactTransitivity (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ρ : Representation ℂ C[e,f] V) :
    Representation.Equiv (U[e,f,ρ]).toRepresentation (W[e,f,ρ]).toRepresentation :=
  compactInducedTransitivity (ID := I_M) (IK := I_K) i[e,f] j[e] ρ
    (contMDiff_nestedCompactStageMaps e f).2

theorem nestedCompactTransitivity_apply (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ρ : Representation ℂ C[e,f] V) (F : (U[e,f,ρ]).toSubmodule) (k : K[J]) :
    (nestedCompactTransitivity e f ρ F).val.val k = (F.val.val k).val.val 1 := rfl

theorem nestedCompactTransitivity_symm_apply (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ρ : Representation ℂ C[e,f] V) (F : (W[e,f,ρ]).toSubmodule) (k : K[J]) (d : M[e]) :
    (((nestedCompactTransitivity e f ρ).symm F).val.val k).val.val d =
      F.val.val (j[e] d * k) :=
  compactInducedTransitivity_symm_apply i[e,f] j[e] ρ
    (contMDiff_nestedCompactStageMaps e f).2 F k d

attribute [local irreducible] nestedCompactTransitivity

/-- The original transitivity map intertwines the actual compact differentials. -/
theorem nestedCompactTransitivity_differential (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ρ : Representation ℂ C[e,f] V) :
    IntertwinesSmoothDifferentials (I := I_K)
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I_K)
        (coind j[e] (T[e,f,ρ]).toRepresentation))
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := I_K) (coind k[e,f] ρ))
      (nestedCompactTransitivity e f ρ).toIntertwiningMap := by
  apply intertwinesSmoothDifferentials


end ClassicalFPP.MatrixNormalization
