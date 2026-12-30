import AlgebraicFPP.Symplectic.SplitSignedFibre
import AlgebraicFPP.Symplectic.RestoredSymmetry

/-! Symmetry of the deviations on the positive absolute content levels.
At level zero the two-row argument imposes no condition. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
namespace ClassicalFPP.SectionFour.RealFineSupport
open private signedPair_axis from AlgebraicFPP.Symplectic.SplitSignedFibre
open SectionSix

variable {n : ℕ} (c : Fin n → ℝ)

def signedExcess (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  if |c i| = 0 then 0 else (signedPair c w i).2 - |c i|

local notation "m" a:arg => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card

theorem symmetric_of_levels (v : Fin n → ℂ)
    (h : ∀ a : ℝ, ∀ ha : 0 < a, ∀ [Nonempty (Fin (m a))],
      ∃ (π σ : Equiv.Perm (Fin (m a))),
        let u := fun i ↦ (compactFactorSigns (contentLevelIndexSet c a).card
          (contentLevelIndexSet c (-a)).card (π i) : ℂ) *
          v ((contentLocalProductAxes c a ha).symm (.inl (π i)))
        ∀ i, u (σ i) = 2 * (a : ℂ) - u i) :
    SymmetricDifferences (fun i ↦ |c i|) (signedExcess c (fun i ↦ (v i).re)) := by
  apply SymmetricDifferences.of_fibre_permutations
  intro a k hk e
  have ha : 0 ≤ a := (abs_nonneg _).trans_eq (e (Classical.choice hk)).property
  rcases ha.eq_or_lt with h₀ | ha
  · subst a
    refine ⟨Equiv.refl _,fun i ↦ ?_⟩
    have hi : |c (e i).val| = 0 := (e i).property
    simp [signedExcess,hi]
  let b := contentLocalFactorAxes c a ha
  letI : Nonempty (Fin (m a)) := ⟨b.symm (e (Classical.choice hk))⟩
  obtain ⟨π,σ,hσ⟩ := h a ha
  let j := e.trans (π.trans b).symm
  let w := signedExcess c (fun i ↦ (v i).re)
  have he (i : Fin k) : w (e i).val =
      ((compactFactorSigns (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card
        (π (j i)) : ℂ) * v ((contentLocalProductAxes c a ha).symm (.inl (π (j i))))).re - a := by
    have hx : |c (e i).val| = a := (e i).property
    have hy : b (π (j i)) = e i := (π.trans b).apply_symm_apply _
    unfold w signedExcess
    rw [hx,if_neg ha.ne',← hy]
    change (signedPair c _ (contentLocalFactorAxes c a ha (π (j i))).val).2 - a = _
    rw [← contentLocalProductAxes_inl,signedPair_axis]
  refine ⟨(j.trans σ).trans j.symm,fun i ↦ ?_⟩
  change w (e (j.symm (σ (j i)))).val = -w (e i).val
  have hπ := hσ (j i)
  dsimp only at hπ
  rw [he,he,j.apply_symm_apply,hπ]
  simp only [Complex.sub_re,two_mul,Complex.add_re,Complex.ofReal_re]
  ring

end ClassicalFPP.SectionFour.RealFineSupport
