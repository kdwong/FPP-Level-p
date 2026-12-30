import AlgebraicFPP.Symplectic.SiegelFineOrder
import AlgebraicFPP.Symplectic.SiegelGradingEntries
import ClassicalFPP.SectionFiveQuaternionicContentGradedRootComparison
import ClassicalFPP.SectionFiveQuaternionicSiegelComplexification

/-! The fine parabolic inside the Siegel Levi in terms of the ordered contents. -/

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

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

private theorem grade (α : Weight p) (β : Weight q) (S : Set ℂ)
    (x : ℂ ⊗[ℝ] quaternionicSiegelRealLie ε hε) :
    (f) x ∈ quaternionicContentGradingPart α β S ↔
      ∀ i j, (quaternionicContentCoordinates α β i : ℂ) -
        (quaternionicContentCoordinates α β j : ℂ) ∉ S → (A) x i j = 0 :=
  siegel_grading_iff (E) (quaternionicContentGrading α β)
    (fun i ↦ (quaternionicContentCoordinates α β i : ℂ))
    (quaternionicContentGrading_matrix α β) S ((f) x) ((A) x)
    (quaternionicSiegelComplexification_matrix ε hε x)

include hd hw

theorem parabolic_iff (x : ℂ ⊗[ℝ] quaternionicSiegelRealLie ε hε) :
    (f) x ∈ quaternionicContentParabolic α β ↔
      ∀ i j, (b) i < (b) j → (A) x i j = 0 := by
  change (f) x ∈ (quaternionicContentParabolic α β).toSubmodule ↔ _
  rw [quaternionicContentParabolic_eq_gradingPart,grade]
  simp only [Set.mem_setOf_eq,Complex.sub_re,Complex.ofReal_re,not_le,sub_neg,
    fine_lt hd hw]

theorem radical_iff (x : ℂ ⊗[ℝ] quaternionicSiegelRealLie ε hε) :
    (f) x ∈ quaternionicContentRadical α β ↔
      ∀ i j, ¬ (b) j < (b) i → (A) x i j = 0 := by
  change (f) x ∈ (quaternionicContentRadical α β).toSubmodule ↔ _
  rw [quaternionicContentRadical_eq_gradingPart,grade]
  simp only [Set.mem_setOf_eq,Complex.sub_re,Complex.ofReal_re,sub_pos,fine_lt hd hw]

end ClassicalFPP.SectionFive.SiegelBlocks
