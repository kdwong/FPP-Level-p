import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagRowChamber
import AlgebraicFPP.IntegralFlagReselection
import AlgebraicFPP.IntegralFlagOrderedFrame

/-! A regular element with strictly descending coordinates in the oriented basis. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 980000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing




variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))

variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    (D : CompactWeightData P)
    (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (S : PlaneSigns a b ε δ)
local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "coord" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "u" => signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD
local notation "w" => signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

theorem oriented_reselection (hpos : D.positiveElement = u) :
    ∃ R : Reselection D, RowOrder R.t (fun i ↦ S.basis (basis₀) (.inl i)) ∧
      RowOrder R.t (fun i ↦ S.basis (basis₀) (.inr i)) := by
  let x := signaturePositivePlaneCoordinate a b
  let t := (coord).symm fun i ↦ (S.units i)⁻¹ • x i
  have ht (i) : (w) i t = (S.units i)⁻¹ • x i :=
    congrFun ((coord).apply_symm_apply _) i
  have he (i) : S.basis (basis₀) i t = x i := by
    rw [PlaneSigns.apply, signatureChosenCompactDualBasis_apply, ht, smul_inv_smul]
  let p := cartanWeightRealEvaluation D.h (u)
  let q := cartanWeightRealEvaluation D.h t
  have ha (i) : q ((w) (.inl i)) =
      if S.top.flip i then -p ((w) (.inl i)) else p ((w) (.inl i)) := by
    change ((w) (.inl i) t).re = if S.top.flip i then
      -((w) (.inl i) (u)).re else ((w) (.inl i) (u)).re
    rw [ht,signatureChosenCompactWeight_on_positiveElement]
    simp only [PlaneSigns.units,Sum.elim_inl,RowSigns.inverse_apply]
    split <;> simp [x]
  have hb (i) : q ((w) (.inr i)) =
      if S.bottom.flip i then -p ((w) (.inr i)) else p ((w) (.inr i)) := by
    change ((w) (.inr i) t).re = if S.bottom.flip i then
      -((w) (.inr i) (u)).re else ((w) (.inr i) (u)).re
    rw [ht,signatureChosenCompactWeight_on_positiveElement]
    simp only [PlaneSigns.units,Sum.elim_inr,RowSigns.inverse_apply]
    split <;> simp [x]
  have hsign (χ : D.h.root) :
      (χ.val t).re ≠ 0 ∧ (0 < (χ.val D.positiveElement).re ↔ 0 < (χ.val t).re) := by
    suffices hv : q χ.val.toLinear ≠ 0 ∧ (0 < p χ.val.toLinear ↔ 0 < q χ.val.toLinear) from
      ⟨hv.1,(iff_of_eq (congrArg (fun z ↦ 0 < (χ.val z).re) hpos)).trans hv.2⟩
    have hr : χ.val.toLinear ∈
        compactRowCoordinateRoots (Fin ε) (fun i ↦ (w) (.inl i)) ∪
        compactRowCoordinateRoots (Fin δ) (fun i ↦ (w) (.inr i)) := by
      rw [← signature_chosen_compact_roots (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD]
      exact ⟨χ, rfl⟩
    rcases hr with hr|hr
    · exact S.top.chamber _ p q
        (signatureChosenPositiveElement_first_pos (Fin ε) (Fin δ) P D hθ hD)
        (signatureChosenPositiveElement_first_strictAnti (Fin ε) (Fin δ) P D hθ hD) ha hr
    exact S.bottom.chamber _ p q
      (signatureChosenPositiveElement_second_pos (Fin ε) (Fin δ) P D hθ hD)
      (signatureChosenPositiveElement_second_strictAnti (Fin ε) (Fin δ) P D hθ hD) hb hr
  refine ⟨⟨t,fun χ ↦ (hsign χ).1,fun χ ↦ (hsign χ).2⟩,?_,?_⟩
  · change RowOrder t _
    constructor
    · intro i
      rw [he]
      exact descendingNatCoordinate_pos i
    intro i j hij
    simp only [he]
    exact descendingNatCoordinate_strictAnti a hij
  change RowOrder t _
  constructor
  · intro i
    rw [he]
    exact descendingNatCoordinate_pos i
  intro i j hij
  simp only [he]
  exact descendingNatCoordinate_strictAnti b hij

#print axioms oriented_reselection
end ClassicalFPP.SectionSix
