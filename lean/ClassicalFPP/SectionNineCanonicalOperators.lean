import ClassicalFPP.SectionNineReduced
import ClassicalFPP.SectionNineBraid

/-! Construction of the normalized operators on the traceless diagonal
space for a dominant exponent. The construction is valid on walls. -/

noncomputable section
namespace ClassicalFPP.SectionNine
open RankOneTransition Descent
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {n : ℕ} {d : ℝ}
local notation "I" => Fin (n+1)

theorem reflection_coroot (i : Fin n) : reflection i (coroot i) = -coroot i := by
  apply Subtype.ext
  funext j
  change (coroot i).val (adjacent i j) = -(coroot i).val j
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  by_cases ha : j = i.castSucc
  · subst j
    simp [coroot,adjacent,h,h.symm]
  by_cases hb : j = i.succ
  · subst j
    simp [coroot,adjacent,h,h.symm]
  rw [adjacent,Equiv.swap_apply_of_ne_of_ne ha hb]
  simp [coroot,ha,hb]

private theorem orthogonal (i j : Fin n) (h : i.succ < j.castSucc) (v : Diagonal n) :
    reflection i (reflection j v) = reflection j (reflection i v) :=
  Subtype.ext (funext fun k ↦ congrArg v.val (disjoint_commute h k).symm)

private theorem adjacent_relation (i j : Fin n) (h : i.succ = j.castSucc) (v : Diagonal n) :
    reflection i (reflection j (reflection i v)) = reflection j (reflection i (reflection j v)) :=
  Subtype.ext (funext fun k ↦ congrArg v.val (overlapping_braid h k))

def normalizedRelations (hd : 0 < d) {ξ : I → ℝ} (hξ : Antitone ξ) :
    Descent.Relations n (Module.End ℝ (Diagonal n)) where
  first := LinearMap.id
  step σ i F := (operator (reflection i) d (ξ (σ i.succ) - ξ (σ i.castSucc))).comp F
  commute σ i j h hi hj F := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := Descent.disjoint h
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply,exchange,Equiv.trans_apply,h₁,h₂,h₃,h₄]
    exact ExchangeRelations.disjoint (orthogonal i j h) hd
      (sub_nonneg.mpr (hξ hi.le)) (sub_nonneg.mpr (hξ hj.le)) (F v)
  braid σ i j h hi hj F := by
    obtain ⟨hr,hl,ha,hb⟩ := overlap h
    apply LinearMap.ext
    intro v
    have e : ξ (σ j.succ) - ξ (σ i.castSucc) =
        (ξ (σ i.succ) - ξ (σ i.castSucc)) + (ξ (σ j.succ) - ξ (σ j.castSucc)) := by
      rw [h]
      ring
    have t := ExchangeRelations.braid (reflection_sq i) (reflection_sq j)
      (adjacent_relation i j h) hd (sub_nonneg.mpr (hξ hi.le))
      (sub_nonneg.mpr (hξ hj.le)) (F v)
    rw [← e] at t
    simp only [LinearMap.comp_apply,exchange,Equiv.trans_apply,hr,hl,ha,hb]
    simp only [adjacent,Equiv.swap_apply_left,Equiv.swap_apply_right]
    simpa only [h] using t

/-- The product of simple normalized operators for the specified ordering. -/
def normalizedProduct (hd : 0 < d) (σ : Equiv.Perm I) (ξ : I → ℝ) :
    Module.End ℝ (Diagonal n) := by
  classical
  exact if hξ : Antitone ξ then (normalizedRelations hd hξ).product σ else 0

/-- The elementary reflection formula determines consistent normalized
intertwiners, without any strict dominance hypothesis. -/
def SphericalOperators.canonical (n : ℕ) (hd : 0 < d) : SphericalOperators n d where
  simple i x := operator (reflection i) d x
  fixed i _ _ v hv := RankOneTransition.fixed
    (show reflection i v = v from Subtype.ext (funext (Equiv.apply_swap_eq_self hv)))
  differential i x hx := by
    have h := add_pos_of_pos_of_nonneg hd hx
    rw [map_smul,RankOneTransition.negative (reflection_coroot i) h.ne',smul_smul,
      transitionRatio,mul_div_cancel₀ _ h.ne']
  normalized := normalizedProduct hd
  identity ξ hξ := by
    rw [normalizedProduct,dif_pos hξ]
    exact (normalizedRelations hd hξ).product_one
  compose σ i hi ξ hξ := by
    simp only [normalizedProduct,dif_pos hξ]
    exact (normalizedRelations hd hξ).product_exchange σ i hi

/-- Any system satisfying the two rank-one transition identities and the
composition law has this product at each dominant parameter. -/
theorem SphericalOperators.unique_on_dominant (F : SphericalOperators n d) (hd : 0 < d)
    {ξ : I → ℝ} (hξ : Antitone ξ) (σ : Equiv.Perm I) :
    F.normalized σ ξ = normalizedProduct hd σ ξ := by
  revert σ
  apply permutation_induction
  · exact (F.identity ξ hξ).trans ((canonical n hd).identity ξ hξ).symm
  intro σ i hi ih
  rw [F.compose σ i hi ξ hξ,F.simple_eq hd _ _ (sub_nonneg.mpr (hξ hi.le)),ih]
  exact ((canonical n hd).compose σ i hi ξ hξ).symm

end ClassicalFPP.SectionNine
