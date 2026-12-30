import ClassicalFPP.SectionEightComponentEntries

/-! The complementary summand is fixed when one pair of levels is refined. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)
open SectionFour SectionSeven ABPTV RationalComodule

namespace StarCoordinates
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation] (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "Π₁" => Sites.componentSupport S a
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "f₁" => StarCoordinates.unitaryLie C V S hg a ha

variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'} (V' : BottomLayerCartan D Q')
  (hf : V'.compactGrading = C.diagonalElement (S.componentGrade a))

local notation "v" => DiagonalChamber.entry (Sites.componentGrade S a)
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "D₁" => diagonalEntries (z₁)
local notation "L₃" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q') : 𝔤)

theorem coarse_entry_eq (i j) (he : ((v) i : ℂ) = ((v) j : ℂ)) :
    D₁ i = D₁ j := by
  rw [DiagonalChamber.entry_cast,DiagonalChamber.entry_cast,
    ← S.unitary_of_component a,← S.unitary_of_component a]
  rw [Complex.ofReal_injective he]

/-- The same two opposite eigenspaces still define a real direct
summand when the grading is refined on their sum. -/
def componentCut [Nontrivial (Fin n)] (hD : D.HasKillingNorm) :
    OrthogonalCut Q' C.phi (Π₁) := by
  have hn : 1 < n := by
    simpa only [Fintype.card_fin] using
      (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (Fin n)))
  refine C.gradedCut hD Q' (by omega) (Π₁) ?_ (fun i ↦ ((v) i : ℂ))
    (C.component_diagonal S a V' hf) ?_
  · intro i
    change (D₁ (opposite i) = (a : ℂ) ∨ D₁ (opposite i) = -(a : ℂ)) ↔
      (D₁ i = (a : ℂ) ∨ D₁ i = -(a : ℂ))
    rw [entries_opposite,neg_inj,neg_eq_iff_eq_neg,or_comm]
  intro i j he
  change (D₁ i = (a : ℂ) ∨ D₁ i = -(a : ℂ)) ↔
    (D₁ j = (a : ℂ) ∨ D₁ j = -(a : ℂ))
  rw [coarse_entry_eq S a i j he]

include hg hf

theorem refined_component_le : (L₃) ≤ (L₀) := by
  intro X h
  refine ⟨h.1,?_⟩
  rw [centralizer_coordinates C.phi Q.grading.val (D₁) (C.unitary_diagonal V S hg),
    commute_diagonal_iff]
  have hx := (centralizer_coordinates C.phi Q'.grading.val (fun i ↦ ((v) i : ℂ))
    (C.component_diagonal S a V' hf) X).mp h.2
  exact fun i j hij ↦ coarse_entry_eq S a i j
    ((commute_diagonal_iff _ _).mp hx i j hij)

/-- The complementary Lie algebra is unchanged, including its central part. -/
theorem refined_complement :
    CompactFactor.block C.phi (Π₁)ᶜ Q'.grading.val = (L₂) := by
  let d' := fun i ↦ ((v) i : ℂ)
  have h' := C.component_diagonal S a V' hf
  have h := C.unitary_diagonal V S hg
  apply SetLike.ext
  intro X
  change (CompactFactor.Supported (Π₁)ᶜ (C.phi X).val ∧ ⁅X,Q'.grading.val⁆ = 0) ↔ (CompactFactor.Supported (Π₁)ᶜ (C.phi X).val ∧ ⁅X,Q.grading.val⁆ = 0)
  rw [centralizer_coordinates C.phi Q'.grading.val d' h',
    centralizer_coordinates C.phi Q.grading.val (D₁) h,commute_diagonal_iff,commute_diagonal_iff]
  constructor
  · rintro ⟨hm,hx⟩
    exact ⟨hm,fun i j hij ↦ coarse_entry_eq S a i j (hx i j hij)⟩
  rintro ⟨hm,hx⟩
  exact ⟨hm,fun i j hij ↦ congrArg Complex.ofReal
    (S.complement_entry a i j (hm i j hij).1 (hx i j hij))⟩

end StarCoordinates

end ClassicalFPP.SectionEight
