import ClassicalFPP.SectionEightArea

/-! Factorization into moving differences, sums and end reflections. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n
open Signed RankOneTransition
variable {x : Fin (n+1) → ℝ} {S : Set (Fin (n+1))} {δ t c : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace AreaOperators
variable (F : AreaOperators x S (1/2 + δ - |t|) V)

/-- Move the sum of the split generators through a signed ordering.
Every factor with positive speed is strictly past its rank-one wall. -/
theorem factorization (hm : Moving x δ t S) (hx : Antitone x) (hc : 0 ≤ 1/2 + δ - |t|)
    (σ : Signed n) :
    ∃ (B : Module.End ℝ V) (es : List (Exchange V)),
      B (F.area (speed S)) = F.area (speed S) ∧
      reflections es (F.area (speed S)) = F.area (act σ (speed S)) ∧
      ∀ s, 0 ≤ s → F.A σ s = (exchanges es s).comp B := by
  have hz := speed_anti hm hx
  apply Signed.induction (speed S) hz (speed_nonneg S) (fun w ↦
    ∃ (B : Module.End ℝ V) (es : List (Exchange V)),
      B (F.area (speed S)) = F.area (speed S) ∧
      reflections es (F.area (speed S)) = F.area (act w (speed S)) ∧
      ∀ s, 0 ≤ s → F.A w s = (exchanges es s).comp B) _ _ _ σ
  · intro w hw
    obtain ⟨hconst,hfix⟩ := F.internal hz w hw
    exact ⟨F.A w 0, [], hfix, by rw [hw]; rfl,hconst⟩
  · intro w i hi ih
    have h : act w label i.castSucc < act w label i.succ :=
      lt_of_not_ge fun h ↦ hi.not_ge (act_mono hz (speed_nonneg S) w _ _ h)
    let D : Exchange V := ⟨F.R i, F.involutive i, 2,
      act w x i.succ - act w x i.castSucc,
      act w (speed S) i.succ - act w (speed S) i.castSucc,
      by norm_num, swap_gap hm w i hi, sub_pos.mpr hi⟩
    obtain ⟨B,es,hB,he,ht⟩ := ih
    refine ⟨B,D :: es,hB,?_,fun s hs ↦ ?_⟩
    · change F.R i (reflections es (F.area (speed S))) = _
      rw [he,F.permutes,swap_act]
      apply congrArg F.area
      funext j
      exact congrArg (act w (speed S)) (adjacent_involutive i j)
    rw [F.pair w i h s hs,ht s hs]
    rfl
  intro w hi ih
  have h : act w label l < 0 :=
    lt_of_not_ge fun h ↦ hi.not_ge (act_last (speed_nonneg S) w h)
  have hu := last_gap hm w hi
  have hv : 0 < -act w (speed S) l := neg_pos.mpr hi
  let D : Exchange V := ⟨F.L, F.last_involutive, 1/2 + δ - |t|, -act w x l,
    -act w (speed S) l, hc, hu, hv⟩
  obtain ⟨B,es,hB,he,ht⟩ := ih
  refine ⟨B,D :: es,hB,?_,fun s hs ↦ ?_⟩
  · change F.L (reflections es (F.area (speed S))) = _
    rw [he,F.changes,flip_act,lastChange_twice]
  have hd : 1/2 + δ - |t| < endParameter x S w s :=
    hu.trans_le (le_add_of_nonneg_right (mul_nonneg hv.le hs))
  rw [F.last w h s hs,F.regular_end _ hd,ht s hs]
  rfl

/-- On the exterior-square multiplicity space a gap or terminal violation
forces a negative vector. The internal operators need not be invertible. -/
theorem negative [FiniteDimensional ℝ V] (hm : Moving x δ t S) (hx : Antitone x)
    (hc : 0 ≤ 1/2 + δ - |t|) (g : LinearMap.BilinForm ℝ V)
    (hg : Continuous fun p : V × V ↦ g p.1 p.2)
    (hp : ∀ v, v ≠ 0 → 0 < g v v)
    (hs : ∀ s : ℝ, 0 ≤ s → ∀ v w, g (F.A (longest n) s v) w = g (F.A (longest n) s w) v) :
    ∃ v, g (F.A (longest n) 0 v) v < 0 := by
  obtain ⟨B,es,hB,he,ht⟩ := F.factorization hm hx hc (longest n)
  have hz : F.area (speed S) ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := hm.nonempty
    have h₀ := congrFun (F.faithful (h.trans (map_zero F.area).symm)) i
    simp [speed,hi] at h₀
  rw [longest_act,map_neg] at he
  rw [ht 0 le_rfl]
  apply spherical_negative g hg hp B es _ _ hz hB he
  intro s h v w
  have h₀ := hs s h v w
  rw [ht s h] at h₀
  exact h₀

end AreaOperators
end ClassicalFPP.SectionEight
