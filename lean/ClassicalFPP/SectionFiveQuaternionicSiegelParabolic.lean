import ClassicalFPP.SectionFiveQuaternionicSiegelGrading
import ClassicalFPP.OrdinaryFineFixedAction
import ClassicalFPP.AdjointPairAction
import ClassicalFPP.CompactParabolicDominance
import ClassicalFPP.RootGradedLeviProjectionProperties
import ClassicalFPP.RootGradedLeviRootSpaces
import ClassicalFPP.SectionFiveQuaternionicGradingReal
import ClassicalFPP.SectionFiveQuaternionicFullGradingReal
import ClassicalFPP.SectionFiveQuaternionicGradedParabolic
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-! The rational Siegel parabolic of the original quaternionic group. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "𝔥" => quaternionicFullCartan ε hε
local notation "H" => quaternionicSiegelGrading p q
local notation "Coord" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "K" => quaternionicSiegelCompactLeviAmbientPair p q
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "qRoot" => nonnegativeRootSubalgebra 𝔥 H
local notation "lRoot" => zeroRealRootSubalgebra 𝔥 H
local notation "uRoot" => positiveRootSubalgebra 𝔥 H

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : Module.Flat ℂ Coord := by
  letI : Module.Free ℂ Coord := Module.Free.of_divisionRing ℂ Coord
  exact Module.Flat.of_free
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

private abbrev siegelAdjointModule : GKModule K :=
  GKModule.restrictCompact (quaternionicLieCentralizerRestrictionPair p q (H).val)
    (GKModule.adjointModule (P).pairCoordinates (P).preservesBracket
      (P).adjoint_differential)

private def siegelEigenspace (z : ℂ) :
    letI := (K).adjoint
    TauCeti.Subcomodule ℂ Coord G :=
  OrdinaryInduction.fixedActionEigenspace (siegelAdjointModule p q) (H).val
    (quaternionicSiegelCompactLeviAmbientPair_fixes_grading p q) z

private theorem siegelEigenspace_toSubmodule (z : ℂ) :
    letI := (K).adjoint
    (siegelEigenspace p q z).toSubmodule = (LieAlgebra.ad ℂ G (H).val).eigenspace z := by
  letI := (K).adjoint
  ext v
  exact (OrdinaryInduction.mem_fixedActionEigenspace (siegelAdjointModule p q) (H).val
    (quaternionicSiegelCompactLeviAmbientPair_fixes_grading p q) z v).trans
      Module.End.mem_eigenspace_iff.symm

private def siegelGradingPart (S : Set ℂ) :
    letI := (K).adjoint
    TauCeti.Subcomodule ℂ Coord G :=
  letI := (K).adjoint
  ⨆ z ∈ S, siegelEigenspace p q z

private theorem siegelGradingPart_toSubmodule (S : Set ℂ) :
    letI := (K).adjoint
    (siegelGradingPart p q S).toSubmodule =
      ⨆ a : Module.Dual ℂ 𝔥, ⨆ (_ : a H ∈ S),
        (rootSpace 𝔥 (a : 𝔥 → ℂ)).toSubmodule := by
  letI := (K).adjoint
  simp only [siegelGradingPart, TauCeti.Subcomodule.iSup_toSubmodule]
  have he : (⨆ z ∈ S, (siegelEigenspace p q z).toSubmodule) =
      ⨆ z ∈ S, (LieAlgebra.ad ℂ G (H).val).eigenspace z := by
    apply iSup_congr
    intro z
    apply iSup_congr
    intro _
    exact siegelEigenspace_toSubmodule p q z
  rw [he]
  simp only [cartan_ad_eigenspace_eq_rootSum 𝔥 H]
  apply le_antisymm
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun a ↦ ?_
    exact le_iSup_of_le a.1 (le_iSup_of_le (a.property.symm ▸ hz) le_rfl)
  · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    exact le_iSup_of_le (a H) (le_iSup_of_le ha
      (le_iSup (fun b : {b : Module.Dual ℂ 𝔥 // b H = a H} ↦
        (rootSpace 𝔥 (b.1 : 𝔥 → ℂ)).toSubmodule) ⟨a, rfl⟩))

private def siegelSubcomodule (L : LieSubalgebra ℂ G) (S : Set ℂ)
    (hL : L.toSubmodule = ⨆ a : Module.Dual ℂ 𝔥, ⨆ (_ : a H ∈ S),
      (rootSpace 𝔥 (a : 𝔥 → ℂ)).toSubmodule) :
    letI := (K).adjoint
    TauCeti.Subcomodule ℂ Coord G := by
  letI := (K).adjoint
  let N := siegelGradingPart p q S
  have hN : N.toSubmodule = L.toSubmodule :=
    (siegelGradingPart_toSubmodule p q S).trans hL.symm
  refine TauCeti.Subcomodule.ofSubmodule L.toSubmodule ?_
  rw [← hN]
  exact fun _ hx ↦ N.coact_mem hx

private def siegelParabolicSubcomodule :=
  siegelSubcomodule p q qRoot {z | 0 ≤ z.re} (by
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule,
      Set.mem_setOf_eq])

private def siegelLeviSubcomodule :=
  siegelSubcomodule p q lRoot {z | z.re = 0}
    (zeroRealRootSubalgebra_toSubmodule 𝔥 H)

private def siegelRadicalSubcomodule :
    letI := (K).adjoint
    TauCeti.Subcomodule ℂ Coord G :=
  siegelSubcomodule p q uRoot {z : ℂ | 0 < z.re} (by
    change (⨆ a : Module.Dual ℂ 𝔥, ⨆ (_ : 0 < (a H).re),
      rootSpace 𝔥 (a : 𝔥 → ℂ)).toSubmodule = _
    simp only [LieSubmodule.iSup_toSubmodule, Set.mem_setOf_eq])

/-- The compact Siegel centralizer has tangent algebra contained in the zero-grade Levi. -/
theorem quaternionicSiegelCompactLevi_inclusion_mem_levi
    (D : AlgebraicGroupLieAlgebra ℂ Coord) : (K).inclusion D ∈ lRoot := by
  have h1 : tangentFunctional Coord D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  have hd := LinearMap.congr_fun ((siegelAdjointModule p q).differential D) (H).val
  change ⁅(K).inclusion D, (H).val⁆ =
    LinearMap.tensorComponent (tangentFunctional Coord D) ((K).adjoint.coact (H).val) at hd
  have hfixed := congrArg (LinearMap.tensorComponent (tangentFunctional Coord D))
    (quaternionicSiegelCompactLeviAmbientPair_fixes_grading p q)
  have hzero : LinearMap.tensorComponent (tangentFunctional Coord D)
      ((H).val ⊗ₜ[ℂ] (1 : Coord)) = 0 := by
    change tangentFunctional Coord D 1 • (H).val = 0
    rw [h1, zero_smul]
  have hd0 : ⁅(K).inclusion D, (H).val⁆ = 0 := (hd.trans hfixed).trans hzero
  have he : (K).inclusion D ∈ (LieAlgebra.ad ℂ G (H).val).eigenspace 0 := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H).val, (K).inclusion D⁆ = (0 : ℂ) • (K).inclusion D
    have hz : ⁅(H).val, (K).inclusion D⁆ = 0 :=
      (lie_skew (H).val ((K).inclusion D)).symm.trans
        ((congrArg (fun x : G ↦ -x) hd0).trans (neg_zero))
    exact hz.trans (zero_smul ℂ ((K).inclusion D)).symm
  change (K).inclusion D ∈ (lRoot).toSubmodule
  have hle : (LieAlgebra.ad ℂ G (H).val).eigenspace 0 ≤ (lRoot).toSubmodule := by
    rw [cartan_ad_eigenspace_eq_rootSum 𝔥 H, zeroRealRootSubalgebra_toSubmodule]
    refine iSup_le fun a ↦ ?_
    exact le_iSup_of_le a.1 (le_iSup_of_le (by rw [a.property]; rfl) le_rfl)
  exact hle he

def quaternionicSiegelGradedLeviPair : PairCoordinates Coord lRoot where
  inclusion :=
    { toFun D := ⟨(K).inclusion D, quaternionicSiegelCompactLevi_inclusion_mem_levi p q D⟩
      map_add' D E := Subtype.ext ((K).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((K).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((K).inclusion.map_lie D E) }
  adjoint := letI := (K).adjoint; (siegelLeviSubcomodule p q).instComodule

def quaternionicSiegelGradedParabolicPair : PairCoordinates Coord qRoot where
  inclusion := (LieSubalgebra.inclusion (zeroRealRootSubalgebra_le_nonnegative 𝔥 H)).comp
    (quaternionicSiegelGradedLeviPair p q).inclusion
  adjoint := letI := (K).adjoint; (siegelParabolicSubcomodule p q).instComodule

private abbrev siegelRadicalModule : LieSubmodule ℂ qRoot G where
  toSubmodule := (uRoot).toSubmodule
  lie_mem := fun {Y} {_v} hv ↦ nonnegative_lie_positive 𝔥 H Y.property hv

/-- The proper theta-stable Siegel parabolic with its actual rational compact centralizer. -/
def quaternionicSiegelProperParabolic
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i : Fin p ⊕ Fin q) : ProperThetaStableParabolic (P) Coord where
  C := quaternionicContentCompatiblePositiveCartan α β hα hβ
  grading := H
  imaginary_compact := quaternionicDiagonalGrading_imaginary_compact ε hε (fun _ ↦ 1)
  grading_real := quaternionicFullCartan_root_grading_real ε hε (fun _ ↦ 1)
  adapted := quaternionicContentCompatiblePositiveCartan_siegel_adapted p q α β hα hβ
  q := qRoot
  l := lRoot
  parabolic_space := nonnegativeRootSubalgebra_root_space 𝔥 H
  levi_space := zeroRealRootSubalgebra_root_space 𝔥 H
  proper := by
    unfold quaternionicSiegelGrading
    rw [← quaternionicGradedParabolic_eq_fullRoot ε hε (fun _ ↦ 1)]
    exact quaternionicGradedParabolic_proper ε hε (fun _ ↦ 1) (fun _ ↦ zero_lt_one) i
  theta_stable Y := by
    unfold quaternionicSiegelGrading
    rw [← quaternionicGradedParabolic_eq_fullRoot ε hε (fun _ ↦ 1)]
    exact quaternionicGradedParabolic_theta ε hε (fun _ ↦ 1) Y
  cartan_le_levi := cartan_le_zeroRealRootSubalgebra 𝔥 H
  levi_le_parabolic := zeroRealRootSubalgebra_le_nonnegative 𝔥 H
  projection := nonnegativeRootLeviProjection 𝔥 H
  projection_levis := nonnegativeRootLeviProjection_left 𝔥 H
  projection_kernel := nonnegativeRootLeviProjection_kernel 𝔥 H
  restriction := (quaternionicSiegelCompactLeviRestriction p q).hom
  restriction_surjective := quaternionicLieCentralizerRestriction_surjective p q (H).val
  restriction_kernel := quaternionicSiegelCompactLeviRestriction_kernel p q
  compactInclusion := coordinateTangentMap (quaternionicSiegelCompactLeviRestriction p q).hom
  compact_differential := coordinateTangentMap_functional (quaternionicSiegelCompactLeviRestriction p q).hom
  ambientPair := K
  parabolicPair := quaternionicSiegelGradedParabolicPair p q
  leviPair := quaternionicSiegelGradedLeviPair p q
  ambient_inclusion := rfl
  ambient_adjoint := rfl
  parabolic_inclusion := rfl
  levi_inclusion := rfl
  parabolic_adjoint := letI := (K).adjoint; (siegelParabolicSubcomodule p q).subtype.map_coact
  levi_adjoint := letI := (K).adjoint; (siegelLeviSubcomodule p q).subtype.map_coact
  radicalCoaction := letI := (K).adjoint; (siegelRadicalSubcomodule p q).instComodule
  radical_adjoint := letI := (K).adjoint; (siegelRadicalSubcomodule p q).subtype.map_coact
  radicalAction := LieModule.toEnd ℂ qRoot (siegelRadicalModule p q)
  radical_lie := fun _ _ ↦ rfl

end ClassicalFPP.SectionFive
