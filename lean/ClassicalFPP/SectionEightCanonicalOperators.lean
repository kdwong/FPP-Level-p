import ClassicalFPP.SectionEightSignedRelations
import ClassicalFPP.SectionEightEndReflection

/-! The normalized operator on the area forms of the residual quaternionic
orthogonal principal series. The exceptional scalar at the origin is arbitrary. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.PlaneOperators
open SectionNine Signed RankOneTransition
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : ℕ} {c : ℝ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n

/-- The local formulas satisfy every relation at a pair of descents. -/
def relations (hc : 0 ≤ c) (a : ℝ) {ξ : I → ℝ} (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j) :
    Signed.Relations n (Module.End ℝ (I → ℝ)) where
  first := LinearMap.id
  pair w i F := (exchangeMap i (act w ξ i.succ - act w ξ i.castSucc)).comp F
  last w F := (endMap n (endScalar c a (-act w ξ l))).comp F
  commute w i j h hi hj F := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := Descent.disjoint h
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,swap_act,Function.comp_apply,h₁,h₂,h₃,h₄]
    have orth (f : I → ℝ) : pairReflection i (pairReflection j f) =
        pairReflection j (pairReflection i f) :=
      funext fun k ↦ congrArg f (Descent.disjoint_commute h k).symm
    exact ExchangeRelations.disjoint orth (by norm_num : (0:ℝ) < 2)
      (sub_nonneg.mpr (act_mono hξ hn w _ _ hi.le))
      (sub_nonneg.mpr (act_mono hξ hn w _ _ hj.le)) (F v)
  braid w i j h hi hj F := by
    obtain ⟨hr,hl,ha,hb⟩ := Descent.overlap h
    apply LinearMap.ext
    intro v
    have e : act w ξ j.succ - act w ξ i.castSucc =
        (act w ξ i.succ - act w ξ i.castSucc) + (act w ξ j.succ - act w ξ j.castSucc) := by
      rw [h]
      ring
    have rel (f : I → ℝ) : pairReflection i (pairReflection j (pairReflection i f)) =
        pairReflection j (pairReflection i (pairReflection j f)) :=
      funext fun k ↦ congrArg f (Descent.overlapping_braid h k)
    have t := ExchangeRelations.braid (pairReflection_twice i) (pairReflection_twice j)
      rel (by norm_num : (0:ℝ) < 2) (sub_nonneg.mpr (act_mono hξ hn w _ _ hi.le))
      (sub_nonneg.mpr (act_mono hξ hn w _ _ hj.le)) (F v)
    rw [← e] at t
    simp only [LinearMap.comp_apply,swap_act,Function.comp_apply,hr,hl,ha,hb]
    simp only [adjacent,Equiv.swap_apply_left,Equiv.swap_apply_right]
    simpa only [h] using t
  end_commute w i h _ _ F := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,swap_act,flip_act,Function.comp_apply,separate_end h,
      lastChange,if_neg h,if_neg (Fin.castSucc_lt_last i).ne]
    exact separate i h _ _ (F v)
  end_braid w i h hi hl F := by
    apply LinearMap.ext
    intro v
    have h₁ : adjacent i l = i.castSucc := by rw [← h]; exact Equiv.swap_apply_right _ _
    have h₂ : adjacent i i.castSucc = l := (Equiv.swap_apply_left _ _).trans h
    have hy := neg_nonneg.mpr (act_last_nonpos hn w hl)
    have hxy : -act w ξ l ≤ -act w ξ i.castSucc := by
      rw [← h]
      exact neg_le_neg (act_mono hξ hn w _ _ hi.le)
    have eq := reflection_equation i h hy hxy (endScalar_eq hc (hy.trans hxy) a)
      (endScalar_eq hc hy a) (F v)
    simp only [LinearMap.comp_apply,h,swap_act,flip_act,Function.comp_apply,lastChange,
      if_neg (Fin.castSucc_lt_last i).ne,if_true,h₁,h₂]
    rw [show -act w ξ i.castSucc - -act w ξ l = act w ξ l - act w ξ i.castSucc by ring,
      show -act w ξ i.castSucc + -act w ξ l = -act w ξ l - act w ξ i.castSucc by ring] at eq
    rw [show -act w ξ i.castSucc - act w ξ l = -act w ξ l - act w ξ i.castSucc by ring,
      show -act w ξ i.castSucc - -act w ξ l = act w ξ l - act w ξ i.castSucc by ring]
    exact eq

def product (hc : 0 ≤ c) (a : ℝ) (w : Signed n) (ξ : I → ℝ) :
    Module.End ℝ (I → ℝ) :=
  if h : Antitone ξ ∧ ∀ i, 0 ≤ ξ i then (relations hc a h.1 h.2).product w else 0

theorem reflection_diff (i : E) :
    pairReflection i (plane i.castSucc - plane i.succ) = -(plane i.castSucc - plane i.succ) := by
  funext j
  change (plane i.castSucc - plane i.succ) (adjacent i j) = _
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  by_cases hl : j = i.castSucc
  · subst j; simp [plane,adjacent,h,h.symm]
  by_cases hr : j = i.succ
  · subst j; simp [plane,adjacent,h,h.symm]
  rw [adjacent,Equiv.swap_apply_of_ne_of_ne hl hr]
  simp [plane,hl,hr]

/-- The complete system of operators, including the singular parameters. -/
def canonical (n : ℕ) (hc : 0 ≤ c) (a : ℝ) : PlaneOperators n c where
  pair := exchangeMap
  last u := endMap n (endScalar c a u)
  pair_fixed i _ _ f hf := RankOneTransition.fixed
    (show pairReflection i f = f from adjacent_fix i hf.symm)
  last_fixed _ _ _ hf := endMap_fixed _ hf
  pair_diff i u hu := by
    have h : (2:ℝ) + u ≠ 0 := by linarith
    rw [map_smul,exchangeMap,RankOneTransition.negative (reflection_diff i) h,smul_smul,
      show 4 + 2*u = 2 * (2+u) by ring,mul_assoc,transitionRatio,mul_div_cancel₀ _ h]
    ring_nf
  last_diff u hu := by
    rw [map_smul,endMap_plane,smul_smul,endScalar_eq hc hu]
  normalized := product hc a
  identity ξ hξ hn := by
    rw [product,dif_pos ⟨hξ,hn⟩]
    exact (relations hc a hξ hn).product_one
  pair_comp w i hi ξ hξ hn := by
    simp only [product,dif_pos (show Antitone ξ ∧ ∀ j, 0 ≤ ξ j from ⟨hξ,hn⟩)]
    exact (relations hc a hξ hn).product_pair hi
  last_comp w hl ξ hξ hn := by
    simp only [product,dif_pos (show Antitone ξ ∧ ∀ j, 0 ≤ ξ j from ⟨hξ,hn⟩)]
    exact (relations hc a hξ hn).product_last hl

theorem canonical_end (hc : 0 ≤ c) (a : ℝ) : (canonical n hc a).PreservesEndLine :=
  fun _ ↦ ⟨_,endMap_plane _⟩

end ClassicalFPP.SectionEight.PlaneOperators
