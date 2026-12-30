import AlgebraicFPP.QuaternionicDiagonal
import AlgebraicFPP.TypeACoroot

/-! The positive diagonal Cartan of the quaternionic special linear group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

theorem regular_compact (α : C.matrixRealization.h.root) :
    (α.val (C.embed D.positiveElement)).re ≠ 0 := by
  obtain ⟨i,j,hij,hr⟩ := (C.matrixRealization.coordinates 0).roots α
  change ((C.matrixRealization.positive 0).rootSystem.root α (C.embed D.positiveElement)).re ≠ 0
  rw [hr,LinearMap.sub_apply,Complex.sub_re]
  rcases i with i|i <;> rcases j with j|j
  · rw [C.coordinates_inl,C.coordinates_inl]
    exact sub_ne_zero.mpr (C.order.injective.ne (fun h ↦ hij (congrArg Sum.inl h)))
  · rw [C.coordinates_inl,C.coordinates_inr,Complex.neg_re]
    linarith [C.positive i,C.positive j]
  · rw [C.coordinates_inr,C.coordinates_inl,Complex.neg_re]
    linarith [C.positive i,C.positive j]
  · rw [C.coordinates_inr,C.coordinates_inr,Complex.neg_re,Complex.neg_re,neg_sub_neg]
    exact sub_ne_zero.mpr (C.order.injective.ne (fun h ↦ hij (congrArg Sum.inr h.symm)))

/-- The compact positive element orders the full set of diagonal entries.
In particular no auxiliary refinement is needed at a repeated angular degree. -/
def fullCartan : PositiveCartan 𝔤 where
  h := C.matrixRealization.h
  positiveElement := C.embed D.positiveElement
  regular := C.regular_compact

def fullCoordinates : DiagonalRepresentation C.fullCartan (J) :=
  ⟨C.phi,C.injective,C.units,fun S ↦ C.matrixRealization.diagonal_eq S.property⟩

private theorem grading_pos (μ : Fin n → ℕ) (i : Fin n) :
    0 ≤ quaternionicGrading μ (.inl i) := by
  simp only [quaternionicGrading,Sum.elim_inl]
  split_ifs <;> positivity

private theorem grading_mono {μ : Fin n → ℕ} (hm : Antitone μ) :
    Antitone fun i ↦ quaternionicGrading μ (.inl i) := by
  intro i j hij
  have h := hm hij
  have h' : (μ j : ℝ) ≤ μ i := by exact_mod_cast h
  simp only [quaternionicGrading, Sum.elim_inl]
  split_ifs <;> first | omega | linarith | positivity

private theorem grading_neg (μ : Fin n → ℕ) (i : Fin n) :
    quaternionicGrading μ (.inr i) = -quaternionicGrading μ (.inl i) := by
  by_cases h : μ i = 0 <;> simp [quaternionicGrading, h]

theorem grading_real (μ : Fin n → ℕ) (α : C.fullCartan.h.root) :
    (α.val (C.grading μ)).im = 0 := by
  obtain ⟨i,j,_,hr⟩ := C.fullCoordinates.roots α
  change (C.fullCartan.rootSystem.root α (C.grading μ)).im = 0
  rw [hr,LinearMap.sub_apply]
  change ((C.matrixRealization.coordinates (C.grading μ)).e i (C.grading μ) -
    (C.matrixRealization.coordinates (C.grading μ)).e j (C.grading μ)).im = 0
  rw [C.grading_entry,C.grading_entry,Complex.sub_im]
  simp

theorem grading_adapted {μ : Fin n → ℕ} (hm : Antitone μ)
    (α : C.fullCartan.h.root) (hα : C.fullCartan.rootBase.IsPos α) :
    0 ≤ (α.val (C.grading μ)).re := by
  obtain ⟨i,j,_,hr⟩ := C.fullCoordinates.roots α
  have hp := (C.fullCartan.rootBase_isPos_iff α).mp hα
  change 0 < (C.fullCartan.rootSystem.root α (C.embed D.positiveElement)).re at hp
  change 0 ≤ (C.fullCartan.rootSystem.root α (C.grading μ)).re
  rw [hr,LinearMap.sub_apply,Complex.sub_re,sub_pos] at hp
  rw [hr,LinearMap.sub_apply,Complex.sub_re,sub_nonneg]
  let F := C.matrixRealization.coordinates (C.grading μ)
  change (F.e j (C.embed D.positiveElement)).re < (F.e i (C.embed D.positiveElement)).re at hp
  change (F.e j (C.grading μ)).re ≤ (F.e i (C.grading μ)).re
  unfold F at hp ⊢
  rw [C.grading_entry,C.grading_entry,Complex.ofReal_re,Complex.ofReal_re]
  rcases i with i|i <;> rcases j with j|j
  · rw [C.coordinates_inl,C.coordinates_inl] at hp
    exact grading_mono hm (le_of_not_gt fun h ↦ (C.order h).not_ge hp.le)
  · rw [grading_neg]
    exact (neg_nonpos.mpr (grading_pos μ j)).trans (grading_pos μ i)
  · rw [C.coordinates_inl,C.coordinates_inr,Complex.neg_re] at hp
    linarith [C.positive i,C.positive j]
  · rw [C.coordinates_inr,C.coordinates_inr,Complex.neg_re,Complex.neg_re,
      neg_lt_neg_iff] at hp
    rw [grading_neg,grading_neg,neg_le_neg_iff]
    exact grading_mono hm (le_of_not_gt fun h ↦ (C.order h).not_ge hp.le)

end Matrices
end TypeC
end ClassicalFPP.SectionNine
