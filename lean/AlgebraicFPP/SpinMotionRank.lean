import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenMinimal
import AlgebraicFPP.SpinZeroDimensions

/-! The split torus of signature (1,1) admits no deformation of Lemma 7.1. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option quotPrecheck false
namespace ClassicalFPP.SectionSeven

variable {a b r t ε δ : ℕ}
local notation "J₁" => OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)

theorem LineMotion.rank_bound {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
    (h : LineMotion d x I) : 2 < 2 * c + d := by
  obtain ⟨i,hi⟩ := h.nonempty
  by_contra! hle
  have hi₀ := i.isLt
  have hc : c = 1 := by omega
  obtain ⟨j,hj,_⟩ := h.fixedZero (by omega) (by omega)
  have he : i = j := Fin.ext (by omega)
  exact hj (he ▸ hi)

variable {α : Weight a} {β : Weight b}

theorem retained_moving_card {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : r = zeroRank α β ε δ) (hn : t = zeroRank β α δ ε)
    (hc : (zeroSet (contents α β ε δ)).card = c) (hδ : (ε + δ) % 2 = d)
    (h : LineMotion d x I) :
    2 < Fintype.card (J₁) := by
  have hz := zero_dimensions ha hb he hd
  dsimp only at hz
  rw [hc,hδ,← hm,← hn] at hz
  have hi := h.rank_bound
  simp only [OrthogonalCompactIndex,CompactRowIndex,Fintype.card_sum,Fintype.card_fin]
  omega

end ClassicalFPP.SectionSeven
