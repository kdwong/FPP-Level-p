import ClassicalFPP.SectionFiveQuaternionicDiagonalGrading
import ClassicalFPP.SectionFiveProjection

/-! The original positive grading and Siegel containment for the contents of Lemma 5.1. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε

def quaternionicContentCoordinates (α : Weight p) (β : Weight q) : Fin p ⊕ Fin q → ℝ :=
  fun i ↦ content (sites α β) (Sum.elim (site α) (site β) i)

theorem quaternionicContentCoordinates_ge_half {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (i : Fin p ⊕ Fin q) :
    1 / 2 ≤ quaternionicContentCoordinates α β i := by
  apply content_ge_half hα hβ
  rw [← enumeration_sites α β finSumFinEquiv.symm]
  exact Multiset.mem_map.mpr ⟨finSumFinEquiv i,
    Finset.mem_val.mpr (Finset.mem_univ _), by simp⟩

theorem quaternionicContentCoordinates_pos {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (i : Fin p ⊕ Fin q) :
    0 < quaternionicContentCoordinates α β i :=
  lt_of_lt_of_le (by norm_num) (quaternionicContentCoordinates_ge_half hα hβ i)

def quaternionicContentGrading (α : Weight p) (β : Weight q) : ℂ ⊗[ℝ] g₀ :=
  quaternionicDiagonalGrading ε hε (quaternionicContentCoordinates α β)

theorem quaternionicContentGrading_matrix (α : Weight p) (β : Weight q) :
    (E) (quaternionicContentGrading α β) =
      symplecticLevi (Matrix.diagonal (fun i ↦ (quaternionicContentCoordinates α β i : ℂ))) :=
  quaternionicDiagonalGrading_matrix ε hε _

theorem quaternionicContentGrading_theta (α : Weight p) (β : Weight q) :
    complexificationLieEquiv (quaternionicSymplecticCartan ε hε)
      (quaternionicContentGrading α β) = quaternionicContentGrading α β :=
  quaternionicDiagonalGrading_theta ε hε _

def quaternionicContentParabolic (α : Weight p) (β : Weight q) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  quaternionicGradedParabolic ε hε (quaternionicContentCoordinates α β)

theorem quaternionicContentParabolic_le_siegel {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) :
    quaternionicContentParabolic α β ≤
      (symplecticSiegelParabolic (Fin p ⊕ Fin q)).comap (E).toLieHom :=
  quaternionicGradedParabolic_le_siegel ε hε _ (quaternionicContentCoordinates_pos hα hβ)

end ClassicalFPP.SectionFive
