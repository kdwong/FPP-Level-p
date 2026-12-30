import ClassicalFPP.SectionEightCanonicalOperators

/-! The rank-one differential identities determine the product on every
dominant exponent once the action at the exceptional end has been fixed. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.PlaneOperators
open SectionNine Signed RankOneTransition
set_option autoImplicit false
set_option maxHeartbeats 510000
variable {n : ℕ} {c a : ℝ} (F : PlaneOperators n c)
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n

theorem last_scalar (hc : 0 ≤ c) (ha : c = 0 → F.last 0 (plane l) = a • plane l)
    (u : ℝ) (hu : 0 ≤ u) : F.last u (plane l) = endScalar c a u • plane l := by
  unfold endScalar
  split
  · next h =>
    have eq : u = 0 := by linarith
    rw [eq]
    exact ha (by linarith)
  · next h =>
    apply smul_right_injective (I → ℝ) h
    dsimp only
    rw [← map_smul,F.last_diff u hu,smul_smul,transitionRatio,mul_div_cancel₀ _ h]

theorem last_determined (hc : 0 ≤ c) (ha : c = 0 → F.last 0 (plane l) = a • plane l)
    (u : ℝ) (hu : 0 ≤ u) : F.last u = endMap n (endScalar c a u) := by
  apply LinearMap.ext
  intro v
  let w := v - v l • plane l
  have hw : w l = 0 := by simp [w,plane]
  have e : v = w + v l • plane l := (sub_add_cancel _ _).symm
  rw [e,map_add,map_add,F.last_fixed _ hu w hw,endMap_fixed _ hw,map_smul,map_smul,
    F.last_scalar hc ha _ hu,endMap_plane]

theorem unique_on_dominant (hc : 0 ≤ c) (ha : c = 0 → F.last 0 (plane l) = a • plane l)
    {ξ : I → ℝ} (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j) (w : Signed n) :
    F.normalized w ξ = product hc a w ξ := by
  revert w
  apply Signed.induction label label_strict.antitone (fun j ↦ (label_pos j).le)
  · intro w hw
    rw [label_faithful w hw]
    exact (F.identity ξ hξ hn).trans ((canonical n hc a).identity ξ hξ hn).symm
  · intro w i hi ih
    have h := sub_nonneg.mpr (act_mono hξ hn w _ _ hi.le)
    rw [F.pair_comp w i hi ξ hξ hn,F.pair_eq i _ h,ih]
    exact ((canonical n hc a).pair_comp w i hi ξ hξ hn).symm
  intro w hl ih
  rw [F.last_comp w hl ξ hξ hn,F.last_determined hc ha _ (neg_nonneg.mpr
    (act_last_nonpos hn w hl)),ih]
  exact ((canonical n hc a).last_comp w hl ξ hξ hn).symm

theorem exists_scalar (hc : 0 ≤ c) (he : F.PreservesEndLine) :
    ∃ a : ℝ, ∀ ξ : I → ℝ, Antitone ξ → (∀ j, 0 ≤ ξ j) →
      ∀ w, F.normalized w ξ = product hc a w ξ := by
  obtain ⟨a,ha⟩ := F.last_line hc he 0 le_rfl
  exact ⟨a,fun _ hξ hn w ↦ F.unique_on_dominant hc (fun _ ↦ ha) hξ hn w⟩

end ClassicalFPP.SectionEight.PlaneOperators
