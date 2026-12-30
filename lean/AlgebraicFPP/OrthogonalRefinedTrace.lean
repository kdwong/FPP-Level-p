import AlgebraicFPP.OrthogonalRefinedRows
import AlgebraicFPP.Symplectic.SiegelBlockCentre

/-! Both changes of the radical trace are counted by the valid
unitary block diagram, with the ordering inherited from the two rows. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 660000
set_option maxRecDepth 2800

namespace ClassicalFPP.SectionSix
open SymplecticSum

open SectionFour
variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {d : UnitaryBlockDatum p q} {r : ℝ}

namespace PositiveInterval

theorem twice_rhoRadical (d : UnitaryBlockDatum p q) (k : Fin d.length) :
    2 * d.rhoRadical k = d.noncompactShift false k + d.noncompactShift true k := by
  have dis (H : Prop) [Decidable H] (x y : ℝ) :
      (if H then x + y else 0) = (if H then x else 0) + (if H then y else 0) := by
    split <;> simp
  simp only [UnitaryBlockDatum.rhoRadical,UnitaryBlockDatum.noncompactShift,dis,
    Finset.sum_add_distrib,Bool.false_eq_true,if_false,if_true]
  ring

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hd : d.IsValid) (hm : R.Matches d r)

include hα hβ hz hd hm

theorem refined_contributions (j : Fin p ⊕ Fin q) :
    let k := Sum.elim d.topBlock d.bottomBlock j
    let v := (d.block k).content - R.shift r
    rowContribution U.refinedX v =
      2 * (planesBelow U.x : ℝ) + p + d.noncompactShift false k ∧
    rowContribution U.refinedY v =
      2 * (planesBelow U.y : ℝ) + q + d.noncompactShift true k := by
  let f := fun k ↦ (d.block k).content - R.shift r
  let k := Sum.elim d.topBlock d.bottomBlock j
  have hf : StrictMono f := fun _ _ hi ↦ sub_lt_sub_right (hd.2.1 hi) _
  have hv := (U.refined_positive hα hβ hz hd hm j).2
  have h₁ : ∀ i, (U.refinedX ∘ R.top) i = f (d.topBlock i) :=
    fun i ↦ U.refined_centres hα hβ hz hd hm (.inl i)
  have h₂ : ∀ i, (U.refinedY ∘ R.bottom) i = f (d.bottomBlock i) :=
    fun i ↦ U.refined_centres hα hβ hz hd hm (.inr i)
  dsimp only
  rw [(U.first hα hβ).contribution _ _ (intervalGrade_monotone U.lower U.upper)
      U.refinedX_grade _ hv,
    (U.second hα hβ).contribution _ _ (intervalGrade_monotone U.lower U.upper)
      U.refinedY_grade _ hv]
  obtain ⟨ta,_,tb⟩ := SectionFive.SiegelBlocks.row_counts _ d.topBlock
    (fun i ↦ (d.block i).topSize) hd.2.2.1 f hf h₁ k
  obtain ⟨ba,_,bb⟩ := SectionFive.SiegelBlocks.row_counts _ d.bottomBlock
    (fun i ↦ (d.block i).bottomSize) hd.2.2.2.1 f hf h₂ k
  dsimp only [k,f] at ta tb ba bb
  simp only [rowContribution,UnitaryBlockDatum.noncompactShift,Bool.false_eq_true,
    if_false,if_true,ta,tb,ba,bb]
  constructor <;> ring

end PositiveInterval
end ClassicalFPP.SectionSix
