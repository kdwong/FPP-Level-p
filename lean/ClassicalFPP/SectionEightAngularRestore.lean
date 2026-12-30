import ClassicalFPP.SectionEightAngularSites
import ClassicalFPP.SectionEightAngularRows
import ClassicalFPP.SectionEightFineTraceComparison
import ClassicalFPP.SectionEightComponentRelativeTrace

/-! The signed compact shift on the finer Levi in ordinary coordinates. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
namespace ClassicalFPP.SectionEight
open SectionFour SectionSix
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
namespace Sites
variable (ha : 0 < a) (d : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card)
  (hd : d.IsValid) (δ : ℝ)
  (ht : ∀ i, (S.radius (contentLevelIndex S.unitaryGrade a i) : ℝ) / 2 =
    unitaryTopSite d.lowestWeight i + δ)
  (hb : ∀ j, (S.radius (contentNegativeLevelIndex S.unitaryGrade a j) : ℝ) / 2 =
    unitaryBottomSite d.lowestWeight j + δ)
local notation "I₀" => Fin p₀ ⊕ Fin q₀
local notation "idx" => Sites.componentIndex S a
local notation "level" => Sum.elim (UnitaryBlockDatum.topBlock d) (UnitaryBlockDatum.bottomBlock d)
local notation "s₀" => Sites.componentShift S a ha δ
include ha hd ht hb

/-- The half-sum of the relative radical supplies precisely the
off-block term at every axis, in either row. -/
theorem angular_radical
    (σ : d.SplitSlot ≃ I₀) (hs : ∀ i, (level) (σ i) = i.1) (j : I₀) :
    levelTrace S.signedContent (S.content ((idx) j)) - S.componentTrace a ha =
      2 * (d.rhoRadical ((level) j) : ℂ) := by
  obtain ⟨h₁,h₂⟩ := S.component_centres a ha d δ hd ht hb
  have he (i : I₀) : S.content ((idx) i) =
      (d.block ((level) i)).content - (s₀) := by
    cases i with
    | inl k => exact h₁ k
    | inr k => exact h₂ k
  obtain ⟨k,rfl⟩ := σ.surjective j
  rw [hs]
  exact S.relative_trace a ha d hd σ (s₀) (fun i ↦ by rw [he,hs]) k

/-- The shift of the compact character is the same determinant
translation as that of the full infinitesimal character. -/
theorem angular_weight
    (σ : d.SplitSlot ≃ I₀) (hs : ∀ i, (level) (σ i) = i.1) (j : I₀) :
    S.orientedLowest ((idx) j) =
      (d.angularWeight j : ℂ) + (δ : ℂ) - (S.componentTrace a ha : ℂ) := by
  have hr := S.angular_radical a ha d hd δ ht hb σ hs j
  rw [orientedLowest]
  cases j with
  | inl i =>
    have hx := congrArg Complex.ofReal (ht i)
    push_cast at hx
    have hy := S.top_compact_trace a ha d hd δ ht hb i
    have hz := top_angular_site d hd i
    simp only [componentIndex,Sum.elim_inl] at hr ⊢
    rw [hy]
    linear_combination hx - hr + hz
  | inr i =>
    have hx := congrArg Complex.ofReal (hb i)
    push_cast at hx
    have hy := S.bottom_compact_trace a ha d hd δ ht hb i
    have hz := bottom_angular_site d hd i
    simp only [componentIndex,Sum.elim_inr] at hr ⊢
    rw [hy]
    linear_combination hx - hr + hz

end Sites

end ClassicalFPP.SectionEight
