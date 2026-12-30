import AlgebraicFPP.OrthogonalRefinedTrace
import AlgebraicFPP.OrthogonalIntervalTrace

/-! The radical half-sum on the refined interval differs from the
original half-sum by exactly the half-sum of the selected unitary datum. -/
noncomputable section
open scoped Classical TensorProduct
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix

open SymplecticSum

open SectionFour
variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {d : UnitaryBlockDatum p q} {r : ℝ}

namespace PositiveInterval

section

variable {l : Fin p ↪o Fin a} {m : Fin q ↪o Fin b}
  (U : PositiveInterval α β ε δ t l m)

theorem trace_positive_level (v : ℝ) (hv : 0 < v) :
    levelTrace U.refinedFull v =
      (rowContribution U.refinedX v : ℂ) + (rowContribution U.refinedY v : ℂ) +
        2 * ((ε * δ : ℕ) : ℂ) - 1 := by
  have h : levelTrace U.refinedFull v = (rowContribution U.refinedFull v : ℂ) - 1 := by
    simp only [levelTrace,fun i ↦ abs_of_nonneg (U.refinedFull_nonneg i),
      rowContribution,SymplecticSum.lower,SymplecticSum.equal]
    push_cast <;> rfl
  have he : rowContribution (fun _ : Fin ε × Fin δ ↦ 0) v =
      2 * ((ε * δ : ℕ) : ℝ) := by
    simp [rowContribution,SymplecticSum.lower,SymplecticSum.equal,hv,hv.ne,Fintype.card_prod]
  rw [h,rowContribution_sum]
  change ((rowContribution (Sum.elim U.refinedX U.refinedY) v +
    rowContribution (fun _ : Fin ε × Fin δ ↦ 0) v : ℝ) : ℂ) - 1 = _
  rw [he,rowContribution_sum]
  push_cast <;> rfl

end

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hd : d.IsValid) (hm : R.Matches d r)

include hα hβ hz hd hm

variable {A g B : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  (e : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h))
  (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin ((ε + δ) % 2)) e)
  (hg : ∀ i, (e i Q.grading).re = U.refinedFull i)

include he hg in
theorem refined_rhoU (hε : ε ≤ 1) (hδ : δ ≤ 1) (j : Fin p ⊕ Fin q) :
    e.repr Q.rhoU (R.fullIndex j) =
      (U.halfTrace : ℂ) + d.rhoRadical (Sum.elim d.topBlock d.bottomBlock j) := by
  let k := Sum.elim d.topBlock d.bottomBlock j
  let v := (d.block k).content - R.shift r
  have hv := (U.refined_positive hα hβ hz hd hm j).1
  have h := positive_radical_level _ e he U.refinedFull hg _ hv
    (U.refined_centres hα hβ hz hd hm j)
  obtain ⟨hx,hy⟩ := U.refined_contributions hα hβ hz hd hm j
  rw [two_smul,map_add,Finsupp.add_apply,U.trace_positive_level _ hv,hx,hy] at h
  have hax := axes_parity ε δ hε hδ
  have hr := congrArg Complex.ofReal (twice_rhoRadical d k)
  dsimp only [k] at hr
  unfold halfTrace
  push_cast at h hax hr ⊢
  linear_combination (h + hax - hr) / 2

end PositiveInterval
end ClassicalFPP.SectionSix
