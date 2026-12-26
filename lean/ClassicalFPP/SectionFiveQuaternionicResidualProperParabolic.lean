import ClassicalFPP.SectionFiveQuaternionicResidualCartan
import ClassicalFPP.SectionFiveQuaternionicLieCentralizer
import ClassicalFPP.SectionFiveQuaternionicFullGradingReal
import ClassicalFPP.SectionFiveQuaternionicGradingReal
import ClassicalFPP.RootGradedLeviRootSpaces
import ClassicalFPP.FixedCartanRootSubcomodule

/-! The cutoff parabolic with its actual rational compact centralizer. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (α : Weight p) (β : Weight q)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "𝔥" => quaternionicFullCartan ε hε
local notation "H" => quaternionicFullCartanParameter ε hε
  (quaternionicResidualRealGradingCoordinates α β)
local notation "P" => originalQuaternionicSymplecticCartanPair p q

/-- The coordinate algebra of the original compact centralizer of the
cutoff element, defined by its matrix centralizer equations. -/
abbrev quaternionicResidualCompactLeviCoordinateAlgebra : CommHopfAlgCat ℂ :=
  quaternionicLieCentralizerCoordinateAlgebra p q (H).val

local notation "Coord" => quaternionicResidualCompactLeviCoordinateAlgebra α β
local notation "K" => quaternionicLieCentralizerAmbientPair p q (H).val
local notation "r" => quaternionicLieCentralizerRestrictionPair p q (H).val
local notation "hH" => quaternionicLieCentralizerAmbientPair_fixes p q (H).val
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

private def residualParabolicSubcomodule :=
  fixedCartanRootSubcomodule r 𝔥 H hH qRoot {z | 0 ≤ z.re} (by
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_setOf_eq])

private def residualLeviSubcomodule :=
  fixedCartanRootSubcomodule r 𝔥 H hH lRoot {z | z.re = 0}
    (zeroRealRootSubalgebra_toSubmodule 𝔥 H)

private def residualRadicalSubcomodule :=
  fixedCartanRootSubcomodule r 𝔥 H hH uRoot {z | 0 < z.re} (by
    change (⨆ a : Module.Dual ℂ 𝔥, ⨆ (_ : 0 < (a H).re),
      rootSpace 𝔥 (a : 𝔥 → ℂ)).toSubmodule = _
    simp only [LieSubmodule.iSup_toSubmodule, Set.mem_setOf_eq])

def quaternionicResidualGradedLeviPair : PairCoordinates Coord lRoot where
  inclusion :=
    { toFun D := ⟨(K).inclusion D, fixedCartan_inclusion_mem_zeroRealRoot r 𝔥 H hH D⟩
      map_add' D E := Subtype.ext ((K).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((K).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((K).inclusion.map_lie D E) }
  adjoint := letI := (K).adjoint; (residualLeviSubcomodule α β).instComodule

def quaternionicResidualGradedParabolicPair : PairCoordinates Coord qRoot where
  inclusion := (LieSubalgebra.inclusion (zeroRealRootSubalgebra_le_nonnegative 𝔥 H)).comp
    (quaternionicResidualGradedLeviPair α β).inclusion
  adjoint := letI := (K).adjoint; (residualParabolicSubcomodule α β).instComodule

private abbrev residualRadicalModule : LieSubmodule ℂ qRoot G where
  toSubmodule := (uRoot).toSubmodule
  lie_mem := fun {Y} {_v} hv ↦ nonnegative_lie_positive 𝔥 H Y.property hv

/-- The proper theta-stable parabolic of the actual cutoff. Properness
requires an exterior coordinate; the identity case is separate. -/
def quaternionicResidualProperParabolic (hα : Antitone α) (hβ : Antitone β)
    (i : Fin p ⊕ Fin q)
    (hi : 2 * zeroLength α + 1 < Sum.elim (site α) (site β) i) :
    ProperThetaStableParabolic P Coord where
  C := quaternionicResidualCompatiblePositiveCartan α β hα hβ
  grading := H
  imaginary_compact := quaternionicDiagonalGrading_imaginary_compact ε hε _
  grading_real := quaternionicFullCartan_root_grading_real ε hε _
  adapted := quaternionicResidualCompatiblePositiveCartan_adapted α β hα hβ
  q := qRoot
  l := lRoot
  parabolic_space := nonnegativeRootSubalgebra_root_space 𝔥 H
  levi_space := zeroRealRootSubalgebra_root_space 𝔥 H
  proper := by
    rw [← quaternionicResidualParabolic_eq_fullRoot α β]
    exact quaternionicResidualParabolic_proper α β i hi
  theta_stable Y := by
    rw [← quaternionicResidualParabolic_eq_fullRoot α β]
    exact quaternionicResidualParabolic_theta α β Y
  cartan_le_levi := cartan_le_zeroRealRootSubalgebra 𝔥 H
  levi_le_parabolic := zeroRealRootSubalgebra_le_nonnegative 𝔥 H
  projection := nonnegativeRootLeviProjection 𝔥 H
  projection_levis := nonnegativeRootLeviProjection_left 𝔥 H
  projection_kernel := nonnegativeRootLeviProjection_kernel 𝔥 H
  restriction := (quaternionicLieCentralizerRestriction p q (H).val).hom
  restriction_surjective := quaternionicLieCentralizerRestriction_surjective p q (H).val
  restriction_kernel := quaternionicLieCentralizerRestriction_kernel p q (H).val
  compactInclusion := coordinateTangentMap (quaternionicLieCentralizerRestriction p q (H).val).hom
  compact_differential := coordinateTangentMap_functional
    (quaternionicLieCentralizerRestriction p q (H).val).hom
  ambientPair := K
  parabolicPair := quaternionicResidualGradedParabolicPair α β
  leviPair := quaternionicResidualGradedLeviPair α β
  ambient_inclusion := rfl
  ambient_adjoint := rfl
  parabolic_inclusion := rfl
  levi_inclusion := rfl
  parabolic_adjoint := letI := (K).adjoint; (residualParabolicSubcomodule α β).subtype.map_coact
  levi_adjoint := letI := (K).adjoint; (residualLeviSubcomodule α β).subtype.map_coact
  radicalCoaction := letI := (K).adjoint; (residualRadicalSubcomodule α β).instComodule
  radical_adjoint := letI := (K).adjoint; (residualRadicalSubcomodule α β).subtype.map_coact
  radicalAction := LieModule.toEnd ℂ qRoot (residualRadicalModule α β)
  radical_lie := fun _ _ ↦ rfl

theorem quaternionicResidualProperParabolic_q (hα : Antitone α) (hβ : Antitone β)
    (i : Fin p ⊕ Fin q)
    (hi : 2 * zeroLength α + 1 < Sum.elim (site α) (site β) i) :
    (quaternionicResidualProperParabolic α β hα hβ i hi).q = quaternionicResidualParabolic α β :=
  (quaternionicResidualParabolic_eq_fullRoot α β).symm

theorem quaternionicResidualProperParabolic_l (hα : Antitone α) (hβ : Antitone β)
    (i : Fin p ⊕ Fin q)
    (hi : 2 * zeroLength α + 1 < Sum.elim (site α) (site β) i) :
    (quaternionicResidualProperParabolic α β hα hβ i hi).l = quaternionicResidualLevi α β :=
  (quaternionicGradedLevi_eq_fullZeroRoot ε hε _).symm

end ClassicalFPP.SectionFive
