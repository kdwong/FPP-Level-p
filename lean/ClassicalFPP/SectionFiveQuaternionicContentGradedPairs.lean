import ClassicalFPP.SectionFiveQuaternionicContentGradedRootComparison

/-! Algebraic pairs for the quaternionic content parabolic and Levi. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "h" => quaternionicFullCartan ε hε

variable (α : Weight p) (β : Weight q)
local notation "B" => quaternionicContentCompactLeviCoordinateAlgebra α β
local notation "PLevi" => quaternionicContentCompactLeviAmbientPair α β
local notation "H" => quaternionicFullCartanParameter ε hε
  (quaternionicContentCoordinates α β)

private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance

def quaternionicContentGradedLeviPair : PairCoordinates B (quaternionicContentLevi α β) where
  inclusion :=
    { toFun D := ⟨(PLevi).inclusion D,
        quaternionicContentCompactLevi_inclusion_mem_levi α β D⟩
      map_add' D E := Subtype.ext ((PLevi).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((PLevi).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((PLevi).inclusion.map_lie D E) }
  adjoint :=
    letI := (PLevi).adjoint
    (quaternionicContentLeviSubcomodule α β).instComodule

def quaternionicContentGradedParabolicPair :
    PairCoordinates B (quaternionicContentParabolic α β) where
  inclusion := (LieSubalgebra.inclusion (quaternionicContentLevi_le_parabolic α β)).comp
    (quaternionicContentGradedLeviPair α β).inclusion
  adjoint :=
    letI := (PLevi).adjoint
    (quaternionicContentParabolicSubcomodule α β).instComodule

def quaternionicContentGradedRadicalCoaction :
    TauCeti.Comodule ℂ B (quaternionicContentRadical α β) :=
  letI := (PLevi).adjoint
  (quaternionicContentRadicalSubcomodule α β).instComodule

def quaternionicContentFullRadicalCoaction :
    TauCeti.Comodule ℂ B (positiveRootSubalgebra h H) :=
  letI := (PLevi).adjoint
  (quaternionicContentFullRadicalSubcomodule α β).instComodule

theorem quaternionicContentGradedLeviPair_inclusion :
    (quaternionicContentLevi α β).incl.comp
      (quaternionicContentGradedLeviPair α β).inclusion =
        (PLevi).inclusion := rfl

theorem quaternionicContentGradedParabolicPair_inclusion :
    (quaternionicContentParabolic α β).incl.comp
      (quaternionicContentGradedParabolicPair α β).inclusion =
        (PLevi).inclusion := rfl

theorem quaternionicContentGradedLeviPair_adjoint :
    ((quaternionicContentLevi α β).incl.toLinearMap.rTensor B).comp
      (quaternionicContentGradedLeviPair α β).adjoint.coact =
        (PLevi).adjoint.coact.comp (quaternionicContentLevi α β).incl.toLinearMap :=
  letI := (PLevi).adjoint
  (quaternionicContentLeviSubcomodule α β).subtype.map_coact

theorem quaternionicContentGradedParabolicPair_adjoint :
    ((quaternionicContentParabolic α β).incl.toLinearMap.rTensor B).comp
      (quaternionicContentGradedParabolicPair α β).adjoint.coact =
        (PLevi).adjoint.coact.comp
          (quaternionicContentParabolic α β).incl.toLinearMap :=
  letI := (PLevi).adjoint
  (quaternionicContentParabolicSubcomodule α β).subtype.map_coact

theorem quaternionicContentGradedRadicalCoaction_adjoint :
    ((quaternionicContentRadical α β).incl.toLinearMap.rTensor B).comp
      (quaternionicContentGradedRadicalCoaction α β).coact =
        (PLevi).adjoint.coact.comp
          (quaternionicContentRadical α β).incl.toLinearMap :=
  letI := (PLevi).adjoint
  (quaternionicContentRadicalSubcomodule α β).subtype.map_coact

theorem quaternionicContentFullRadicalCoaction_adjoint :
    ((positiveRootSubalgebra h H).incl.toLinearMap.rTensor B).comp
      (quaternionicContentFullRadicalCoaction α β).coact =
        (PLevi).adjoint.coact.comp (positiveRootSubalgebra h H).incl.toLinearMap :=
  letI := (PLevi).adjoint
  (quaternionicContentFullRadicalSubcomodule α β).subtype.map_coact

/-- The bracket action of the content parabolic on its positive radical. -/
def quaternionicContentGradedRadicalAction :
    quaternionicContentParabolic α β →ₗ⁅ℂ⁆
      Module.End ℂ (quaternionicContentRadical α β) where
  toFun Y :=
    { toFun := fun v ↦ ⟨⁅(Y : G), (v : G)⁆,
        quaternionicContentParabolic_lie_radical α β Y.property v.property⟩
      map_add' := fun v w ↦ Subtype.ext (lie_add (Y : G) (v : G) (w : G))
      map_smul' := fun z v ↦ Subtype.ext (lie_smul z (Y : G) (v : G)) }
  map_add' Y Z := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (add_lie (Y : G) (Z : G) (v : G))
  map_smul' z Y := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (smul_lie z (Y : G) (v : G))
  map_lie' := by
    intro Y Z
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ⁅⁅(Y : G), (Z : G)⁆, (v : G)⁆ =
      ⁅(Y : G), ⁅(Z : G), (v : G)⁆⁆ - ⁅(Z : G), ⁅(Y : G), (v : G)⁆⁆
    rw [leibniz_lie, add_sub_cancel_right]

theorem quaternionicContentGradedRadicalAction_lie
    (Y : quaternionicContentParabolic α β) (v : quaternionicContentRadical α β) :
    (quaternionicContentGradedRadicalAction α β Y v : G) =
      ⁅(Y : G), (v : G)⁆ := rfl

def quaternionicContentFullRadicalAction :
    quaternionicContentParabolic α β →ₗ⁅ℂ⁆
      Module.End ℂ (positiveRootSubalgebra h H) where
  toFun Y :=
    { toFun := fun v ↦ ⟨⁅(Y : G), (v : G)⁆, by
        change ⁅(Y : G), (v : G)⁆ ∈ positiveRootSubalgebra h H
        have hv : (v : G) ∈ quaternionicContentRadical α β := by
          simpa only [quaternionicContentRadical_eq_fullPositiveRoot α β] using v.property
        have hbr := quaternionicContentParabolic_lie_radical α β Y.property hv
        simpa only [quaternionicContentRadical_eq_fullPositiveRoot α β] using hbr⟩
      map_add' := fun v w ↦ Subtype.ext (lie_add (Y : G) (v : G) (w : G))
      map_smul' := fun z v ↦ Subtype.ext (lie_smul z (Y : G) (v : G)) }
  map_add' Y Z := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (add_lie (Y : G) (Z : G) (v : G))
  map_smul' z Y := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (smul_lie z (Y : G) (v : G))
  map_lie' := by
    intro Y Z
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ⁅⁅(Y : G), (Z : G)⁆, (v : G)⁆ =
      ⁅(Y : G), ⁅(Z : G), (v : G)⁆⁆ - ⁅(Z : G), ⁅(Y : G), (v : G)⁆⁆
    rw [leibniz_lie, add_sub_cancel_right]

theorem quaternionicContentFullRadicalAction_lie
    (Y : quaternionicContentParabolic α β)
    (v : positiveRootSubalgebra h H) :
    (quaternionicContentFullRadicalAction α β Y v : G) =
      ⁅(Y : G), (v : G)⁆ := rfl

end ClassicalFPP.SectionFive
