import ClassicalFPP.SectionEightCanonicalOperators

/-! The ambiguity at the singular end is confined to one coordinate. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.PlaneOperators
open SectionNine Signed
set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 2450
variable {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n
variable {x : Fin (n+1) → ℝ} (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)

theorem exchange_zero (i : Fin n) (v : I → ℝ) : exchangeMap i 0 v = v := by
  funext j
  rw [exchange_apply i le_rfl]
  ring

include hx hn

/-- If a signed permutation fixes the decreasing nonnegative exponents,
its action fixes every coordinate vector orthogonal to the exceptional
last direction. The assertion applies to every vector unless the final
exponent and the end constant both vanish. -/
theorem stabilizer_fixed (a : ℝ) {y : I → ℝ}
    (hy : c + x l = 0 → y l = 0) (w : Signed n) (hw : act w x = x) :
    (canonical n hc a).normalized w x y = y := by
  revert hw
  refine Signed.induction label label_strict.antitone (fun i ↦ (label_pos i).le)
    (fun w ↦ act w x = x → (canonical n hc a).normalized w x y = y) ?_ ?_ ?_ w
  · intro w h _
    rw [label_faithful w h,(canonical n hc a).identity x hx hn]
    rfl
  · intro w i hi ih hw
    have h₁ := act_mono hx hn w _ _ hi.le
    rw [hw] at h₁
    have he := h₁.antisymm (hx Fin.castSucc_lt_succ.le)
    have hfix : act (swap w i) x = x := by rw [swap_act,hw,adjacent_fix i he.symm]
    rw [(canonical n hc a).pair_comp w i hi x hx hn,LinearMap.comp_apply,ih hfix,
      hw,he,sub_self]
    exact exchange_zero i y
  intro w hi ih hw
  have h₁ := act_last_nonpos hn w hi
  rw [hw] at h₁
  have he : x l = 0 := h₁.antisymm (hn l)
  have hfix : act (flip w) x = x := by rw [flip_act,hw,change_fix he]
  rw [(canonical n hc a).last_comp w hi x hx hn,LinearMap.comp_apply,ih hfix,hw,he,neg_zero]
  change endMap n (endScalar c a 0) y = y
  by_cases hz : c = 0
  · exact endMap_fixed _ (hy (by rw [hz,he,zero_add]))
  funext j
  simp [endMap_apply,endScalar,transitionRatio,hz,div_self]

/-- On the indicated subspace even the entire signed product is
independent of the end scalar. -/
theorem independent_on_complement (a b : ℝ) {y : I → ℝ}
    (hy : c + x l = 0 → y l = 0) (w : Signed n) :
    (canonical n hc a).normalized w x y = (canonical n hc b).normalized w x y := by
  refine Signed.induction x hx hn (fun w ↦
    (canonical n hc a).normalized w x y = (canonical n hc b).normalized w x y) ?_ ?_ ?_ w
  · intro w hw
    rw [stabilizer_fixed hc hx hn a hy w hw,stabilizer_fixed hc hx hn b hy w hw]
  · intro w i hi ih
    have h : act w label i.castSucc < act w label i.succ :=
      lt_of_not_ge fun e ↦ hi.not_ge (act_mono hx hn w _ _ e)
    rw [(canonical n hc a).pair_comp w i h x hx hn,(canonical n hc b).pair_comp w i h x hx hn,
      LinearMap.comp_apply,LinearMap.comp_apply,ih]
    rfl
  intro w hi ih
  have h : act w label l < 0 := lt_of_not_ge fun e ↦ hi.not_ge (act_last hn w e)
  rw [(canonical n hc a).last_comp w h x hx hn,(canonical n hc b).last_comp w h x hx hn,
    LinearMap.comp_apply,LinearMap.comp_apply,ih]
  have hne : c + -act w x l ≠ 0 := by linarith
  have he : endScalar c a (-act w x l) = endScalar c b (-act w x l) := by simp [endScalar,hne]
  exact congrArg (fun z ↦ endMap n z ((canonical n hc b).normalized (flip w) x y)) he

end ClassicalFPP.SectionEight.PlaneOperators
