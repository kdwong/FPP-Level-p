import ClassicalFPP.SectionSixTypeDLastSign

/-! The even-even contents projection after fixing the final coordinate sign. -/

noncomputable section
open Module
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem signed_sites_long_content_projection {p q n : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (f : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (s : Fin p ⊕ Fin q → Bool) (hlast : s (f (Fin.last n)) = false) (t : ℝ) (ht : 0 ≤ t) :
    let r := signedRealCoordinateBasis f s
    let b : Fin p ⊕ Fin q → ℕ := Sum.elim (site α 0) (site β 0)
    let v := fun u ↦ (b u : ℝ) + t
    (∀ i j, i < j → |r.repr v j| ≤ r.repr v i) →
    IsOrthogonalRootProjection r (orthogonalPositiveLongRoots r) (v - orthogonalLongRho r)
      (fun u ↦ content (sites α β 0 0) (-t) (b u)) := by
  intro r b v hd
  have hv : ∀ u, 0 ≤ v u := fun u ↦ add_nonneg (Nat.cast_nonneg (b u)) ht
  have hn : ∀ i, 0 ≤ r.repr v i := by
    intro i
    by_cases hi : i = Fin.last n
    · subst i
      rw [signedRealCoordinateBasis_coefficients, hlast]
      exact hv (f (Fin.last n))
    · have hilast : i < Fin.last n := by
        have hne : i.val ≠ n := fun he ↦ hi (Fin.ext he)
        have hbound := i.isLt
        change i.val < n
        omega
      exact (abs_nonneg _).trans (hd i (Fin.last n) hilast)
  have hcoords := signed_nonnegative_coefficients_eq f s v hv hn
  have hanti : Antitone (r.equivFun v) := by
    intro i j hij
    rcases hij.eq_or_lt with he | he
    · subst j
      exact le_rfl
    · exact (le_abs_self _).trans (hd i j he)
  have hsort : Antitone (fun i ↦ b (f i)) := by
    intro i j hij
    have h := hanti hij
    change r.repr v j ≤ r.repr v i at h
    rw [hcoords j, hcoords i] at h
    have hh : (b (f j) : ℝ) ≤ (b (f i) : ℝ) := by dsimp [v] at h; linarith
    exact_mod_cast hh
  have hsource : r.equivFun.symm (fun i ↦ (b (f i) : ℝ) + t) = v := by
    apply r.equivFun.injective
    funext i
    rw [LinearEquiv.apply_symm_apply]
    exact (hcoords i).symm
  have htarget : r.equivFun.symm (fun i ↦ content (sites α β 0 0) (-t) (b (f i))) =
      (fun u ↦ content (sites α β 0 0) (-t) (b u)) := by
    simpa only [zero_sub] using signed_content_reconstruction f s b (sites α β 0 0) 0 t (le_refl 0) ht hn
  have hp := evenEven_content_root_projection hα hβ f hsort t ht r
  dsimp only at hp
  rw [hsource, htarget] at hp
  exact hp

end ClassicalFPP.SectionSix
