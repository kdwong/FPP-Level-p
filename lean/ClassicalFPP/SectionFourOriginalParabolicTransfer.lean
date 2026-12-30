import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourUnfolding
import ClassicalFPP.SectionFourOriginalDirectionalTransfer
import ClassicalFPP.SectionFourShiftedLowestTransfer

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
/-- The horizontal two-strip in the orientation of a unitary witness. -/
def IsDirectionalHorizontalTwoStrip {m : ℕ} (ε : UnitaryDirection)
    (μ ν : Fin m → ℤ) : Prop :=
  match ε with
  | .plus => IsHorizontalTwoStrip μ ν
  | .minus => IsHorizontalTwoStrip ν μ

section SelectedLowest
universe u
variable {A₀ B₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₀] [HopfAlgebra ℂ B₀]
  {P₀ : CartanPair A₀ g₀} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀}
  {Q₀ : ProperThetaStableParabolic P₀ B₀} [Q₀.ambientPair.Presentation] {C₀ : BottomLayerCartan D₀ Q₀}
  {X₀ : HC.{u} ρP₀.pair} (I₀ : ABPTV.BottomLayerInput C₀ X₀) (h23₀ : ABPTV.Theorem23Statement P₀)
local notation "Z₀" => I₀.selectedLevi h23₀

variable {r : ℕ} (label : (Fin (r + 1) → ℤ) → C₀.Weight)
  (hDom : ∀ ν, Antitone ν → C₀.compactDominant (label ν))
  (hNeigh : ∀ ν, Antitone ν → ∀ ε i j, i < j →
    0 < signedContent ν i → signedContent ν j < 0 →
    IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε i j) →
    ∀ δ₀ δ₁, D₀.IsHighestWeight δ₀ (label ν) →
      D₀.IsHighestWeight δ₁ (label (unfoldedDirectionalWeight ν ε i j)) → D₀.IsNeighbor δ₀ δ₁)

include hDom hNeigh

theorem parabolic_compact_transfer
    (H : ABPTV.InvariantHermitianForm ρP₀ X₀) (hH : H.Nondegenerate)
    (b : (Z₀).LeviForm) (hb : b.toForm.Nondegenerate)
    (ν : Fin (r + 1) → ℤ) (hν : Antitone ν) (ε : UnitaryDirection) (i j : Fin (r + 1))
    (hp : 0 < signedContent ν i) (hn : signedContent ν j < 0)
    (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε i j))
    (τ₀ τ₁ : LeviCompactType B₀) :
    let w₀ : C₀.Weight := label ν
    let w₁ : C₀.Weight := label (unfoldedDirectionalWeight ν ε i j)
    C₀.IsLeviLowest (Z₀).inducing τ₀ ((Z₀).lowestWeight + (w₀ - I₀.weight)) →
    C₀.IsLeviHighestWeight τ₁ ((Z₀).lowestWeight + (w₁ - I₀.weight)) →
    ∀ (u : τ₀.isotypic (Z₀).inducing.coaction) (v : τ₁.isotypic (Z₀).inducing.coaction),
      (b.toForm u u).re * (b.toForm v v).re < 0 →
      Antitone ν ∧ Antitone (unfoldedDirectionalWeight ν ε i j) ∧
      IsDirectionalHorizontalTwoStrip ε ν (unfoldedDirectionalWeight ν ε i j) ∧
      IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D₀ X₀) := by
  intro w₀ w₁ hlow hweight u v hopposite
  have hν₁ := unfoldedDirectionalWeight_dominant ν hν ε i j hp hn hrows
  have hij : i < j := by
    by_contra! hji
    linarith [shiftedSites_antitone ν hν hji, site_pos_of_signedContent_pos ν i hp,
      site_neg_of_signedContent_neg ν j hn]
  have hv : (v : (Z₀).inducing.V) ≠ 0 := by
    intro hz
    have hzero : (b.toForm (v : (Z₀).inducing.V) (v : (Z₀).inducing.V)).re = 0 := by
      simp only [hz, map_zero, Complex.zero_re]
    rw [hzero, mul_zero] at hopposite
    exact lt_irrefl _ hopposite
  have hocc := leviType_occurs_of_mem_isotypic τ₁ (Z₀).inducing.coaction v.property hv
  have hindef := first_level_indefinite_of_shifted_lowest I₀ h23₀ H hH b hb τ₀ τ₁ w₀ w₁
    hlow hocc hweight (hDom ν hν)
    (hDom _ hν₁)
    (fun δ₀ δ₁ h₀ h₁ ↦ hNeigh ν hν ε i j hij hp hn hrows δ₀ δ₁ h₀ h₁) u v hopposite
  refine ⟨hν, hν₁, ?_, hindef⟩
  cases ε
  · exact raisedPair_horizontal_of_outer_rows ν hν i j hij hp hn hrows
  · exact loweredPair_horizontal_of_outer_rows ν hν i j hij hp hn hrows

end SelectedLowest

end ClassicalFPP.SectionFour
