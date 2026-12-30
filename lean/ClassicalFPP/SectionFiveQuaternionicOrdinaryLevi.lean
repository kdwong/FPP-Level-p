import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompact
import ClassicalFPP.AdjointGradingLeviProjection

/-! The actual ordinary centralizer Levi and its inherited root projection. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" => quaternionicResidualSplitElement s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] S
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "K" => quaternionicLieCentralizerAmbientPair (s + m) s H
local notation "X" => quaternionicResidualOrdinaryAdjointModule s m d
local notation "hH" => quaternionicLieCentralizerAmbientPair_fixes (s + m) s H

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : Module.Flat ℂ B := by
  letI : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  exact Module.Flat.of_free

private theorem ordinarySplit_eigenspaces :
    (⨆ z : ℂ, (LieAlgebra.ad ℂ G H).eigenspace z) = ⊤ := by
  apply top_unique
  rw [← quaternionicResidualSplit_real_eigenspaces_eq_top s m d]
  exact iSup_le fun r ↦ le_iSup (fun z : ℂ ↦ (LieAlgebra.ad ℂ G H).eigenspace z) (r : ℂ)

private theorem ordinarySplit_eigenvalue_real (z : ℂ) (v : G) (hv : v ≠ 0)
    (he : ⁅H, v⁆ = z • v) : z.im = 0 :=
  (P).split_adjoint_eigenvalue_real S (quaternionicResidualSplitElement_theta s m d) z v hv he

/-- The full zero-grade Levi is the centralizer of the original real split element. -/
abbrev quaternionicResidualOrdinaryLevi : LieSubalgebra ℂ G :=
  OrdinaryInduction.SRV.elementCentralizer H

/-- The positive ordinary radical, with the existing root-space definition. -/
abbrev quaternionicResidualOrdinaryRadical : LieSubalgebra ℂ G := adjointGradingRadical H

local notation "L" => quaternionicResidualOrdinaryLevi s m d

/-- The ordinary Levi projection is the previously proved root projection. -/
def quaternionicResidualOrdinaryLeviProjection : q →ₗ⁅ℂ⁆ L :=
  adjointGradingLeviProjection H (ordinarySplit_eigenspaces s m d)
    (ordinarySplit_eigenvalue_real s m d)

theorem quaternionicResidualOrdinaryLeviProjection_left (z : L) :
    quaternionicResidualOrdinaryLeviProjection s m d
      ⟨z.val, adjointCentralizer_le_nonnegative H z.property⟩ = z :=
  adjointGradingLeviProjection_left H (ordinarySplit_eigenspaces s m d)
    (ordinarySplit_eigenvalue_real s m d) z

theorem quaternionicResidualOrdinaryLeviProjection_kernel (v : q) :
    quaternionicResidualOrdinaryLeviProjection s m d v = 0 ↔
      v.val ∈ quaternionicResidualOrdinaryRadical s m d :=
  adjointGradingLeviProjection_kernel H (ordinarySplit_eigenspaces s m d)
    (ordinarySplit_eigenvalue_real s m d) v

/-- The zero-grade Levi is stable under the full rational compact centralizer. -/
def quaternionicResidualOrdinaryLeviSubcomodule :
    letI := (K).adjoint
    TauCeti.Subcomodule ℂ B G := by
  letI := (K).adjoint
  have hb := ABPTV.compactRestriction_bracket («P» := P)
    (quaternionicLieCentralizerRestrictionPair (s + m) s H)
  let U := fixedAdjointEigenspace (K).adjoint hb H hH 0
  have hU : U.toSubmodule = (L).toSubmodule := by
    rw [show U.toSubmodule = (LieAlgebra.ad ℂ G H).eigenspace 0 from
      fixedAdjointEigenspace_toSubmodule _ hb H hH 0]
    ext v
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    rfl
  refine TauCeti.Subcomodule.ofSubmodule (L).toSubmodule ?_
  rw [← hU]
  exact fun _ hv ↦ U.coact_mem hv

/-- The actual ordinary Levi with its prescribed compact tangent inclusion. -/
def quaternionicResidualOrdinaryLeviPair : GKCoordinates B L where
  inclusion :=
    { toFun D := ⟨(K).inclusion D, quaternionicResidualOrdinaryCompact_inclusion_commutes s m d D⟩
      map_add' D E := Subtype.ext ((K).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((K).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((K).inclusion.map_lie D E) }
  adjoint := letI := (K).adjoint
    (quaternionicResidualOrdinaryLeviSubcomodule s m d).instComodule

theorem quaternionicResidualOrdinaryLeviPair_inclusion :
    (L).incl.comp (quaternionicResidualOrdinaryLeviPair s m d).inclusion = (K).inclusion := rfl

theorem quaternionicResidualOrdinaryLeviPair_adjoint :
    ((L).incl.toLinearMap.rTensor B).comp
      (quaternionicResidualOrdinaryLeviPair s m d).adjoint.coact =
        (K).adjoint.coact.comp (L).incl.toLinearMap :=
  letI := (K).adjoint
  (quaternionicResidualOrdinaryLeviSubcomodule s m d).subtype.map_coact

instance (priority := 100) quaternionicResidualOrdinaryLeviPresentation :
    (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  GKCoordinates.Presentation.subalgebra («P» := K)
    (quaternionicResidualOrdinaryCompactPresentation s m d)
    (quaternionicResidualOrdinaryLeviPair s m d)
    (quaternionicResidualOrdinaryLeviPair_inclusion s m d)
    (quaternionicResidualOrdinaryLeviPair_adjoint s m d)

end ClassicalFPP.SectionFive
