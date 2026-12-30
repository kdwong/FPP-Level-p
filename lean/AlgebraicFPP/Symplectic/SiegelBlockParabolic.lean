import AlgebraicFPP.Symplectic.SiegelFineGrading
import ClassicalFPP.SectionFiveQuaternionicSiegelPair

/-! The block parabolic and its radical inside the Siegel algebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 960000
set_option maxRecDepth 3900
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.SiegelBlocks
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
private local instance siegelFineOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "A" => quaternionicSiegelComplexification ε hε
local notation "f" => complexificationLieHom (quaternionicSiegelRealLie ε hε).incl

variable {α : Weight p} {β : Weight q} {d : UnitaryBlockDatum p q} {t : ℤ}
  (hd : d.IsValid) (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) t)

local notation "L" => quaternionicContentCoordinates α β
local notation "b" => Sum.elim d.topBlock d.bottomBlock

private theorem entries_reindex (d : UnitaryBlockDatum p q)
    (r : Fin d.length → Fin d.length → Prop) (x : quaternionicSiegelComplexLie p q) :
    (∀ i j, r (d.coordinateBlock i) (d.coordinateBlock j) →
      quaternionicSiegelMatrixCoordinates p q x i j = 0) ↔
      ∀ i j, r (Sum.elim d.topBlock d.bottomBlock i) (Sum.elim d.topBlock d.bottomBlock j) →
        (A) x i j = 0 := by
  let e : (Idx) ≃ Fin (p + q) := finSumFinEquiv
  let c := Sum.elim d.topBlock d.bottomBlock
  change (∀ i j, r (c (e.symm i)) (c (e.symm j)) →
    (A) x (e.symm i) (e.symm j) = 0) ↔ _
  constructor
  · intro h i j
    simpa only [Equiv.symm_apply_apply,c] using h (e i) (e j)
  · exact fun h i j ↦ h (e.symm i) (e.symm j)

variable {F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q}
  {C : UnitaryMatrixCoordinates F} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (U : C.BlockInductionCoordinates d B D)

variable (hl : C.lie = quaternionicSiegelMatrixCoordinates p q)
include hd hw hl

theorem matched_parabolic (x : quaternionicSiegelComplexLie p q) :
    x ∈ U.parabolic ↔ (f) x ∈ quaternionicContentParabolic α β := by
  rw [U.parabolic_entries,hl]
  exact (entries_reindex d (· < ·) x).trans (parabolic_iff hd hw x).symm

theorem matched_radical (x : quaternionicSiegelComplexLie p q) :
    x ∈ U.radical ↔ (f) x ∈ quaternionicContentRadical α β := by
  rw [U.radical_entries,hl]
  exact (entries_reindex d (fun i j ↦ ¬ j < i) x).trans (radical_iff hd hw x).symm

end ClassicalFPP.SectionFive.SiegelBlocks
