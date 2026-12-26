import ClassicalFPP.SectionFiveQuaternionicWeightOccurrence
import ClassicalFPP.SectionFiveQuaternionicRationalIrreducible
import ClassicalFPP.SectionFiveHighestWeightDetermination
import ClassicalFPP.FiniteSimpleCentralCharacter
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-! Uniqueness of the highest weight in an original quaternionic compact factor. -/

noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤

/-- A prescribed dominant highest row is the unique highest weight of the same compact factor. -/
theorem originalCompactType_highest_weight_unique
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (a : Weight (n + 1)) (ha : Antitone a)
    (hτ : OriginalCompactTypeHighest n τ (minusculeRowWeight (fun i ↦ (a i : ℂ))))
    (ψ : Module.Dual ℂ 𝔥) (hψ : OriginalCompactTypeHighest n τ ψ) :
    ψ = minusculeRowWeight (fun i ↦ (a i : ℂ)) := by
  letI := τ.action
  let d := (lieAction (Fin τ.dim → ℂ)).comp (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom
  letI : LieRingModule 𝔤 (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ 𝔤 (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
  letI : LieModule.IsIrreducible ℂ 𝔤 (Fin τ.dim → ℂ) := originalCompactType_symplecticIrreducible (n + 1) τ
  letI : Module U (Fin τ.dim → ℂ) := asModule ℂ 𝔤 (Fin τ.dim → ℂ)
  letI : IsScalarTower ℂ U (Fin τ.dim → ℂ) := isScalarTower_asModule ℂ 𝔤 (Fin τ.dim → ℂ)
  letI : SMulCommClass U ℂ (Fin τ.dim → ℂ) := ⟨fun z c v ↦ by
    change (representation ℂ 𝔤 (Fin τ.dim → ℂ) z) (c • v) =
      c • (representation ℂ 𝔤 (Fin τ.dim → ℂ) z) v
    exact map_smul _ c v⟩
  letI : IsSimpleModule U (Fin τ.dim → ℂ) :=
    (isIrreducible_iff_isSimpleModule (R := ℂ) (L := 𝔤) (M := Fin τ.dim → ℂ)
      (asModule_ι_smul ℂ 𝔤 (Fin τ.dim → ℂ))).mp inferInstance
  let hc := exists_finiteSimple_centralCharacter (A := U) (V := Fin τ.dim → ℂ)
  obtain ⟨base, s, H, hcoord, hbase, hreg, hpositive⟩ := exists_minusculePositiveAlgebra n
  obtain ⟨v, hv⟩ := hτ
  obtain ⟨x, hx⟩ := hψ
  exact symplectic_highest_weight_eq base s hcoord H hreg hbase a ha v hv.1
    (fun Y ↦ (asModule_ι_smul ℂ 𝔤 (Fin τ.dim → ℂ) Y.val v).trans
      ((LieModule.mem_weightSpace _ _).mp hv.2.1 Y))
    (fun X ↦ (asModule_ι_smul ℂ 𝔤 (Fin τ.dim → ℂ) X.val v).trans
      (hv.2.2 X.val (Eq.mpr (congrArg (fun N : LieSubalgebra ℂ 𝔤 ↦ X.val ∈ N) hpositive) X.property)))
    hc.choose hc.choose_spec ψ x hx.1
    (fun Y ↦ (asModule_ι_smul ℂ 𝔤 (Fin τ.dim → ℂ) Y.val x).trans
      ((LieModule.mem_weightSpace _ _).mp hx.2.1 Y))
    (fun X ↦ (asModule_ι_smul ℂ 𝔤 (Fin τ.dim → ℂ) X.val x).trans
      (hx.2.2 X.val (Eq.mpr (congrArg (fun N : LieSubalgebra ℂ 𝔤 ↦ X.val ∈ N) hpositive) X.property)))

end ClassicalFPP.SectionFive
