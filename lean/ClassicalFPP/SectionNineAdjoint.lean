import ClassicalFPP.SectionNineEuclidean

/-! Adjointness of the normalized intertwiner for a self-contragredient exponent. -/
noncomputable section
namespace ClassicalFPP.SectionNine
variable {n : ℕ} {d : ℝ} {ξ : Fin (n+1) → ℝ}
local notation "I" => Fin (n+1)

namespace SphericalOperators
variable (F : SphericalOperators n d)

theorem simple_adjoint (hd : 0 < d) (i : Fin n) (u : ℝ) (hu : 0 ≤ u) (v w : Diagonal n) :
    traceForm n (F.simple i u v) w = traceForm n v (F.simple i u w) := by
  rw [F.simple_eq hd i u hu]
  exact RankOneTransition.selfAdjoint _ (traceForm_reflection i) d u v w

/-- The pairing of the operators for σ and its complementary permutation
is unchanged under a simple exchange. This proof includes equal exponents. -/
theorem complementary (hd : 0 < d) (hξ : Antitone ξ) (hw : ∀ j, ξ (Fin.rev j) = -ξ j)
    (v w : Diagonal n) (σ : Equiv.Perm I) :
    traceForm n (F.normalized σ ξ v) (F.normalized (σ.trans Fin.revPerm) ξ w) =
      traceForm n v (F.normalized Fin.revPerm ξ w) := by
  revert σ
  apply permutation_induction
  · rw [F.identity ξ hξ]
    rfl
  intro σ i hi ih
  let τ := ((adjacent i).trans σ).trans Fin.revPerm
  have he (j : I) : τ j = Fin.rev (σ (adjacent i j)) := rfl
  have ht : τ i.succ < τ i.castSucc := by
    rw [he,he,adjacent,Equiv.swap_apply_left,Equiv.swap_apply_right,Fin.rev_lt_rev]
    exact hi
  have hs : (adjacent i).trans τ = σ.trans Fin.revPerm := by
    apply Equiv.ext
    intro j
    change Fin.rev (σ (adjacent i (adjacent i j))) = _
    rw [adjacent_involutive i j]
    rfl
  have hu : ξ (τ i.succ) - ξ (τ i.castSucc) = ξ (σ i.succ) - ξ (σ i.castSucc) := by
    rw [he,he,adjacent,Equiv.swap_apply_right,Equiv.swap_apply_left,hw,hw]
    ring
  rw [F.compose σ i hi ξ hξ,LinearMap.comp_apply,
    F.simple_adjoint hd i _ (sub_nonneg.mpr (hξ hi.le))]
  change traceForm n _ (F.normalized τ ξ w) = _ at ih
  rw [F.compose τ i ht ξ hξ,hs,hu,LinearMap.comp_apply] at ih
  exact ih

theorem reversal_adjoint (hd : 0 < d) (hξ : Antitone ξ) (hw : ∀ j, ξ (Fin.rev j) = -ξ j)
    (v w : Diagonal n) :
    traceForm n (F.normalized Fin.revPerm ξ v) w =
      traceForm n (F.normalized Fin.revPerm ξ w) v := by
  have h := F.complementary hd hξ hw v w Fin.revPerm
  have he : (Fin.revPerm (n := n+1)).trans Fin.revPerm = Equiv.refl _ := by
    apply Equiv.ext
    intro j
    exact Fin.rev_rev j
  rw [he,F.identity ξ hξ,LinearMap.id_apply] at h
  exact h.trans (euclidean_symm _ _)

end SphericalOperators
end ClassicalFPP.SectionNine
