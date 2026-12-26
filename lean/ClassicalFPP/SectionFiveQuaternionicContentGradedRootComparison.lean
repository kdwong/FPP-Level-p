import ClassicalFPP.SectionFiveQuaternionicContentGradedCompact
import ClassicalFPP.SectionFiveQuaternionicContentRootAlgebras
import ClassicalFPP.AdjointPairAction

/-! The root-defined content parabolic, Levi, and radical are grading parts. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "h" => quaternionicFullCartan ε hε

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

variable (α : Weight p) (β : Weight q)
local notation "H" => quaternionicFullCartanParameter ε hε
  (quaternionicContentCoordinates α β)
local notation "A" => quaternionicContentCompactGradingAction α β
local notation "B" => quaternionicContentCompactLeviCoordinateAlgebra α β
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "PLevi" => quaternionicContentCompactLeviAmbientPair α β

private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance

theorem quaternionicContentGradingEigenspace_eq (z : ℂ) :
    (A).eigenspace z =
      ⨆ a : {a : Module.Dual ℂ h // a H = z},
        (rootSpace h (a.1 : h → ℂ)).toSubmodule := by
  let V (t : ℂ) := ⨆ a : {a : Module.Dual ℂ h // a H = t},
    (rootSpace h (a.1 : h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ (A).eigenspace t := by
    refine iSup_le fun a x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    change ⁅(H : G), x⁆ = t • x
    have he : ⁅(H : G), x⁆ = a.1 H • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx H
    rw [he, a.property]
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have he := congrArg LieSubmodule.toSubmodule
      (LieModule.iSup_genWeightSpace_eq_top' ℂ h G)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at he
    rw [← he]
    refine iSup_le fun a ↦ ?_
    exact (le_iSup (fun b : {b : Module.Dual ℂ h // b H = a H} ↦
      (rootSpace h (b.1 : h → ℂ)).toSubmodule) ⟨a.toLinear, rfl⟩).trans
        (le_iSup V (a H))
  exact (congrFun (((A).eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) z).symm

theorem quaternionicContentGradingPart_eq_rootSum (S : Set ℂ) :
    quaternionicContentGradingPart α β S =
      ⨆ a : Module.Dual ℂ h, ⨆ (_ : a H ∈ S),
        (rootSpace h (a : h → ℂ)).toSubmodule := by
  simp only [quaternionicContentGradingPart, quaternionicContentGradingEigenspace_eq]
  apply le_antisymm
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun a ↦ ?_
    exact le_iSup_of_le a.1 (le_iSup_of_le (a.property.symm ▸ hz) le_rfl)
  · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    exact le_iSup_of_le (a H) (le_iSup_of_le ha
      (le_iSup (fun b : {b : Module.Dual ℂ h // b H = a H} ↦
        (rootSpace h (b.1 : h → ℂ)).toSubmodule) ⟨a, rfl⟩))

theorem quaternionicContentParabolic_eq_gradingPart :
    (quaternionicContentParabolic α β).toSubmodule =
      quaternionicContentGradingPart α β {z | 0 ≤ z.re} := by
  rw [quaternionicContentParabolic_eq_fullRoot,
    quaternionicContentGradingPart_eq_rootSum]
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule,
    Set.mem_setOf_eq]

theorem quaternionicContentLevi_eq_gradingPart :
    (quaternionicContentLevi α β).toSubmodule =
      quaternionicContentGradingPart α β {z | z.re = 0} := by
  rw [quaternionicContentLevi_eq_fullZeroRoot,
    quaternionicContentGradingPart_eq_rootSum,
    zeroRealRootSubalgebra_toSubmodule]
  rfl

theorem quaternionicContentRadical_eq_gradingPart :
    (quaternionicContentRadical α β).toSubmodule =
      quaternionicContentGradingPart α β {z | 0 < z.re} := by
  rw [quaternionicContentRadical_eq_fullPositiveRoot,
    quaternionicContentGradingPart_eq_rootSum]
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule,
    Set.mem_setOf_eq]

private def quaternionicContentSubcomoduleOfGradingPart
    (L : LieSubalgebra ℂ G) (S : Set ℂ)
    (hL : L.toSubmodule = quaternionicContentGradingPart α β S) :
    letI := (quaternionicContentCompactLeviAmbientPair α β).adjoint
    TauCeti.Subcomodule ℂ B G := by
  letI := (quaternionicContentCompactLeviAmbientPair α β).adjoint
  let N := quaternionicContentCompactGradingPart α β S
  have hN : N.toSubmodule = L.toSubmodule :=
    (quaternionicContentCompactGradingPart_toSubmodule α β S).trans hL.symm
  refine TauCeti.Subcomodule.ofSubmodule L.toSubmodule ?_
  rw [← hN]
  intro x hx
  exact N.coact_mem hx

def quaternionicContentParabolicSubcomodule :
    letI := (quaternionicContentCompactLeviAmbientPair α β).adjoint
    TauCeti.Subcomodule ℂ B G :=
  quaternionicContentSubcomoduleOfGradingPart α β
    (quaternionicContentParabolic α β) {z | 0 ≤ z.re}
    (quaternionicContentParabolic_eq_gradingPart α β)

def quaternionicContentLeviSubcomodule :
    letI := (quaternionicContentCompactLeviAmbientPair α β).adjoint
    TauCeti.Subcomodule ℂ B G :=
  quaternionicContentSubcomoduleOfGradingPart α β
    (quaternionicContentLevi α β) {z | z.re = 0}
    (quaternionicContentLevi_eq_gradingPart α β)

def quaternionicContentRadicalSubcomodule :
    letI := (quaternionicContentCompactLeviAmbientPair α β).adjoint
    TauCeti.Subcomodule ℂ B G :=
  quaternionicContentSubcomoduleOfGradingPart α β
    (quaternionicContentRadical α β) {z | 0 < z.re}
    (quaternionicContentRadical_eq_gradingPart α β)

def quaternionicContentFullRadicalSubcomodule :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B G :=
  quaternionicContentSubcomoduleOfGradingPart α β
    (positiveRootSubalgebra h H) {z | 0 < z.re} (by
      rw [← quaternionicContentRadical_eq_fullPositiveRoot α β]
      exact quaternionicContentRadical_eq_gradingPart α β)

private abbrev quaternionicContentCompactAdjointModule : GKModule PLevi :=
  GKModule.restrictCompact (quaternionicContentCompactLeviRestrictionPair α β)
    (GKModule.adjointModule (P).pairCoordinates (P).preservesBracket
      (P).adjoint_differential)

/-- The tangent Lie algebra of the compact content centralizer lies in
the zero-grade Levi algebra. -/
theorem quaternionicContentCompactLevi_inclusion_mem_levi
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    (PLevi).inclusion D ∈ quaternionicContentLevi α β := by
  let X := quaternionicContentCompactAdjointModule α β
  let Y : G := (PLevi).inclusion D
  have h1 : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  have hd := LinearMap.congr_fun (X.differential D) (quaternionicContentGrading α β)
  change ⁅(PLevi).inclusion D, quaternionicContentGrading α β⁆ =
    LinearMap.tensorComponent (tangentFunctional B D)
      ((PLevi).adjoint.coact (quaternionicContentGrading α β)) at hd
  have hfixed := congrArg (LinearMap.tensorComponent (tangentFunctional B D))
    (quaternionicContentCompactLeviAmbientPair_fixes_grading α β)
  have hzero : LinearMap.tensorComponent (tangentFunctional B D)
      (quaternionicContentGrading α β ⊗ₜ[ℂ] (1 : B)) = 0 := by
    change tangentFunctional B D 1 • quaternionicContentGrading α β = 0
    rw [h1, zero_smul]
  have hd0 : ⁅Y, quaternionicContentGrading α β⁆ = 0 :=
    (hd.trans hfixed).trans hzero
  have hz : ⁅quaternionicContentGrading α β, Y⁆ = 0 := by
    rw [← lie_skew, hd0, neg_zero]
  have he : Y ∈ (A).eigenspace 0 := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅quaternionicContentGrading α β, Y⁆ = (0 : ℂ) • Y
    rw [hz, zero_smul]
  change Y ∈ (quaternionicContentLevi α β).toSubmodule
  rw [quaternionicContentLevi_eq_gradingPart]
  exact Submodule.mem_iSup_of_mem 0
    (Submodule.mem_iSup_of_mem (by simp : (0 : ℂ).re = 0) he)

end ClassicalFPP.SectionFive
