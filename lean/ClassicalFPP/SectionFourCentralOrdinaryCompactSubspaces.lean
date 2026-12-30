import AlgebraicFPP.Symplectic.FixedTangent
import SharedGK.Modules.Subpairs
import ClassicalFPP.SectionFourCentralOrdinaryCompactPair
import ClassicalFPP.SectionFourOriginalGradedCompact

/-! Rational stability of the actual central ordinary parabolic and its nilradical. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
  TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "P" => centralOriginalOrdinaryAmbientPair s hs
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ g :=
  Langlands.RealCoveringGroups.isKilling_complexification
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- Each eigenspace of the actual split grading is a rational subcomodule
under the full compact stabilizer. -/
def centralOriginalOrdinaryGradingEigenspace (z : ℂ) :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (P).adjoint
  let f : Hom ℂ B g g :=
    ⟨centralOriginalOrdinaryGradingAction s hs - z • LinearMap.id, by
      apply LinearMap.ext
      intro x
      let T : Module.End ℂ g :=
        centralOriginalOrdinaryGradingAction s hs - z • LinearMap.id
      change T.rTensor B ((P).adjoint.coact x) = (P).adjoint.coact (T x)
      dsimp only [T]
      rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul]
      exact congrArg (fun w : g ⊗[ℂ] B ↦ w - z • (P).adjoint.coact x)
        (centralOriginalOrdinaryGradingAction_coact s hs x).symm⟩
  exact RationalComodule.kernel f

theorem centralOriginalOrdinaryGradingEigenspace_toSubmodule (z : ℂ) :
    letI := (P).adjoint
    (centralOriginalOrdinaryGradingEigenspace s hs z).toSubmodule =
      (centralOriginalOrdinaryGradingAction s hs).eigenspace z := by
  letI := (P).adjoint
  change LinearMap.ker (centralOriginalOrdinaryGradingAction s hs - z • LinearMap.id) = _
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

def centralOriginalOrdinaryCompactGradingPart (S : Set ℂ) :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (P).adjoint
  exact ⨆ z ∈ S, centralOriginalOrdinaryGradingEigenspace s hs z

theorem centralOriginalOrdinaryCompactGradingPart_toSubmodule (S : Set ℂ) :
    letI := (P).adjoint
    (centralOriginalOrdinaryCompactGradingPart s hs S).toSubmodule =
      ⨆ z ∈ S, (centralOriginalOrdinaryGradingAction s hs).eigenspace z := by
  letI := (P).adjoint
  change (⨆ z ∈ S, centralOriginalOrdinaryGradingEigenspace s hs z).toSubmodule = _
  simp only [TauCeti.Subcomodule.iSup_toSubmodule]
  apply iSup_congr
  intro z
  apply iSup_congr
  intro hz
  exact centralOriginalOrdinaryGradingEigenspace_toSubmodule s hs z

private theorem centralOriginalOrdinaryGradingEigenspace_rootSum (z : ℂ) :
    (centralOriginalOrdinaryGradingAction s hs).eigenspace z =
      ⨆ α : {α : Module.Dual ℂ (G).cartan // α (G).splitGrading = z},
        (rootSpace (G).cartan (α.1 : (G).cartan → ℂ)).toSubmodule := by
  let V (t : ℂ) := ⨆ α : {α : Module.Dual ℂ (G).cartan // α (G).splitGrading = t},
    (rootSpace (G).cartan (α.1 : (G).cartan → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤
      (centralOriginalOrdinaryGradingAction s hs).eigenspace t := by
    refine iSup_le fun α x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    change ⁅((G).splitGrading : g), x⁆ = t • x
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hx (G).splitGrading).trans
      (congrArg (fun c : ℂ ↦ c • x) α.property)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have he := congrArg LieSubmodule.toSubmodule
      (LieModule.iSup_genWeightSpace_eq_top' ℂ (G).cartan g)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at he
    rw [← he]
    refine iSup_le fun α ↦ ?_
    exact (le_iSup (fun β : {β : Module.Dual ℂ (G).cartan //
      β (G).splitGrading = α (G).splitGrading} ↦
      (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule)
      ⟨α.toLinear, rfl⟩).trans (le_iSup V (α (G).splitGrading))
  exact (congrFun
    (((centralOriginalOrdinaryGradingAction s hs).eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top
      htop).mp hle) z).symm

theorem centralOriginalOrdinaryGradingPart_rootSum (S : Set ℂ) :
    (⨆ z ∈ S, (centralOriginalOrdinaryGradingAction s hs).eigenspace z) =
      ⨆ α : Module.Dual ℂ (G).cartan, ⨆ (_ : α (G).splitGrading ∈ S),
        (rootSpace (G).cartan (α : (G).cartan → ℂ)).toSubmodule := by
  simp only [centralOriginalOrdinaryGradingEigenspace_rootSum s hs hpos μ hμ hlen hform]
  apply le_antisymm
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun α ↦ ?_
    exact le_iSup_of_le α.1 (le_iSup_of_le (α.property.symm ▸ hz) le_rfl)
  · refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
    exact le_iSup_of_le (α (G).splitGrading) (le_iSup_of_le hα
      (le_iSup (fun β : {β : Module.Dual ℂ (G).cartan //
        β (G).splitGrading = α (G).splitGrading} ↦
        (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule) ⟨α, rfl⟩))

theorem centralOriginalOrdinaryParabolic_eq_gradingPart :
    (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule =
      ⨆ z ∈ {z : ℂ | 0 ≤ z.re},
        (centralOriginalOrdinaryGradingAction s hs).eigenspace z := by
  rw [centralOriginalOrdinaryGradingPart_rootSum s hs hpos μ hμ hlen hform]
  simp only [centralOriginalOrdinaryParabolic, nonnegativeRootSubalgebra,
    LieSubmodule.iSup_toSubmodule, Set.mem_setOf_eq]

theorem centralOriginalOrdinaryRadical_eq_gradingPart :
    (positiveRootSubalgebra (G).cartan (G).splitGrading).toSubmodule =
      ⨆ z ∈ {z : ℂ | 0 < z.re},
        (centralOriginalOrdinaryGradingAction s hs).eigenspace z := by
  rw [centralOriginalOrdinaryGradingPart_rootSum s hs hpos μ hμ hlen hform]
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_setOf_eq]

/-- The original ordinary parabolic is stable under the full rational
compact stabilizer of the selected central split element. -/
def centralOriginalOrdinaryParabolicSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (P).adjoint
  let N := centralOriginalOrdinaryCompactGradingPart s hs {z : ℂ | 0 ≤ z.re}
  have hN : N.toSubmodule =
      (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule :=
    (centralOriginalOrdinaryCompactGradingPart_toSubmodule s hs _).trans
      (centralOriginalOrdinaryParabolic_eq_gradingPart s hs hpos μ hμ hlen hform).symm
  refine TauCeti.Subcomodule.ofSubmodule
    (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule ?_
  rw [← hN]
  intro x hx
  exact N.coact_mem hx

/-- The positive root nilradical is stable under the same full compact
stabilizer. -/
def centralOriginalOrdinaryRadicalSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (P).adjoint
  let N := centralOriginalOrdinaryCompactGradingPart s hs {z : ℂ | 0 < z.re}
  have hN : N.toSubmodule =
      (positiveRootSubalgebra (G).cartan (G).splitGrading).toSubmodule :=
    (centralOriginalOrdinaryCompactGradingPart_toSubmodule s hs _).trans
      (centralOriginalOrdinaryRadical_eq_gradingPart s hs hpos μ hμ hlen hform).symm
  refine TauCeti.Subcomodule.ofSubmodule
    (positiveRootSubalgebra (G).cartan (G).splitGrading).toSubmodule ?_
  rw [← hN]
  intro x hx
  exact N.coact_mem hx

theorem centralOriginalOrdinaryLevi_eq_zero_eigenspace :
    (G).levi.toSubmodule =
      (centralOriginalOrdinaryGradingAction s hs).eigenspace 0 := by
  change (LieAlgebra.ad ℂ g (centralRegularComplexSplit s hs)).ker = _
  exact (Module.End.eigenspace_zero _).symm

/-- The actual centralizer Levi is stable under the full rational compact
stabilizer of the selected split element. -/
def centralOriginalOrdinaryLeviSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ B g := by
  letI := (P).adjoint
  let N := centralOriginalOrdinaryGradingEigenspace s hs 0
  have hN : N.toSubmodule = (G).levi.toSubmodule :=
    (centralOriginalOrdinaryGradingEigenspace_toSubmodule s hs 0).trans
      (centralOriginalOrdinaryLevi_eq_zero_eigenspace s hs hpos μ hμ hlen hform).symm
  refine TauCeti.Subcomodule.ofSubmodule (G).levi.toSubmodule ?_
  rw [← hN]
  intro x hx
  exact N.coact_mem hx

theorem centralOriginalOrdinaryCompact_inclusion_mem_levi
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    (P).inclusion D ∈ (G).levi := by
  exact ABPTV.compactRestriction_commutes («P» := originalSymplecticCartanPair n)
    (centralOriginalOrdinaryCompactPairRestriction s hs)
    (centralRegularComplexSplit s hs) (centralOriginalOrdinaryAdjoint_fixes_split s hs) D

/-- The actual ordinary Levi with the full compact stabilizer action. -/
def centralOriginalOrdinaryLeviPair : GKCoordinates B (G).levi where
  inclusion :=
    { toFun D := ⟨(P).inclusion D,
        centralOriginalOrdinaryCompact_inclusion_mem_levi
          s hs hpos μ hμ hlen hform D⟩
      map_add' D E := Subtype.ext ((P).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((P).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((P).inclusion.map_lie D E) }
  adjoint :=
    letI := (P).adjoint
    (centralOriginalOrdinaryLeviSubcomodule s hs hpos μ hμ hlen hform).instComodule

/-- The actual central ordinary parabolic, with the same full compact
stabilizer. -/
def centralOriginalOrdinaryParabolicPair :
    GKCoordinates B
      (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform) where
  inclusion :=
    (LieSubalgebra.inclusion
      (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)).comp
      (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).inclusion
  adjoint :=
    letI := (P).adjoint
    (centralOriginalOrdinaryParabolicSubcomodule s hs hpos μ hμ hlen hform).instComodule

def centralOriginalOrdinaryRadicalCoaction :
    TauCeti.Comodule ℂ B
      (positiveRootSubalgebra (G).cartan (G).splitGrading) :=
  letI := (P).adjoint
  (centralOriginalOrdinaryRadicalSubcomodule s hs hpos μ hμ hlen hform).instComodule

theorem centralOriginalOrdinaryParabolicPair_inclusion :
    (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).incl.comp
        (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).inclusion =
      (P).inclusion := rfl

theorem centralOriginalOrdinaryLeviPair_inclusion :
    (G).levi.incl.comp
        (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).inclusion =
      (P).inclusion := rfl

theorem centralOriginalOrdinaryLeviPair_adjoint :
    ((G).levi.incl.toLinearMap.rTensor B).comp
        (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).adjoint.coact =
      (P).adjoint.coact.comp (G).levi.incl.toLinearMap :=
  letI := (P).adjoint
  (centralOriginalOrdinaryLeviSubcomodule s hs hpos μ hμ hlen hform).subtype.map_coact

theorem centralOriginalOrdinaryParabolicPair_adjoint :
    ((centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).incl.toLinearMap.rTensor B).comp
        (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).adjoint.coact =
      (P).adjoint.coact.comp
        (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).incl.toLinearMap :=
  letI := (P).adjoint
  (centralOriginalOrdinaryParabolicSubcomodule s hs hpos μ hμ hlen hform).subtype.map_coact

theorem centralOriginalOrdinaryRadicalCoaction_adjoint :
    ((positiveRootSubalgebra (G).cartan (G).splitGrading).incl.toLinearMap.rTensor B).comp
        (centralOriginalOrdinaryRadicalCoaction s hs hpos μ hμ hlen hform).coact =
      (P).adjoint.coact.comp
        (positiveRootSubalgebra (G).cartan (G).splitGrading).incl.toLinearMap :=
  letI := (P).adjoint
  (centralOriginalOrdinaryRadicalSubcomodule s hs hpos μ hμ hlen hform).subtype.map_coact

instance (priority := 100) centralOrdinaryLeviPresentation :
    (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform).Presentation :=
  (centralOrdinaryAmbientPresentation s hs).subalgebra
    (centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryLeviPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryLeviPair_adjoint s hs hpos μ hμ hlen hform)

instance (priority := 100) centralOrdinaryParabolicPresentation :
    (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform).Presentation :=
  (centralOrdinaryAmbientPresentation s hs).subalgebra
    (centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryParabolicPair_inclusion s hs hpos μ hμ hlen hform)
    (centralOriginalOrdinaryParabolicPair_adjoint s hs hpos μ hμ hlen hform)

end ClassicalFPP.SectionFour
