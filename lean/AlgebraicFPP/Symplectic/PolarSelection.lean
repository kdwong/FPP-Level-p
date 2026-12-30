import AlgebraicFPP.Symplectic.PolarMatching
import AlgebraicFPP.Symplectic.PolarBlockInvolution

/-! Choice of the involution preserving a given compact character. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000

namespace ClassicalFPP.PolarRestriction.Frame

variable {I : Type*} [Fintype I] (s : I → Bool)

private def rightEquiv : {i // s i = false} ≃ {i // s i ≠ true} :=
  Equiv.subtypeEquivRight fun i ↦ by cases s i <;> decide

private def leftEquiv : {i // s i = true} ≃ {i // s i ≠ false} :=
  Equiv.subtypeEquivRight fun i ↦ by cases s i <;> decide

theorem choose_frame (w : I → ℂ) (m : ℂ)
    (hpair : ∀ i j, s i ≠ s j → w i + w j = 2*m)
    (hunequal : Fintype.card {i // s i = true} ≠ Fintype.card {i // s i = false} →
      ∀ i, w i = m) :
    ∃ (D : Frame s) (b : Bool), (b = true → ∀ i, D.mate i ≠ i) ∧
      ∀ i, w i + w (D.permutation b i) = 2*m := by
  have hr := Fintype.card_congr (rightEquiv s)
  have hl := Fintype.card_congr (leftEquiv s)
  rcases lt_trichotomy (Fintype.card {i // s i = true})
      (Fintype.card {i // s i = false}) with ht | ht | ht
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (ht.le.trans hr.le)
    obtain ⟨D,_,_⟩ := exists_of_embedding s true e
    exact ⟨D,false,by simp,fun i ↦ by
      change w i + w i = _
      rw [hunequal ht.ne,two_mul]⟩
  · let e := Fintype.equivOfCardEq (ht.trans hr)
    obtain ⟨D,_,hd⟩ := exists_of_embedding s true e.toEmbedding
    have hn := hd e.surjective
    exact ⟨D,true,fun _ ↦ hn,fun i ↦ hpair i (D.mate i) (D.cross i (hn i)).symm⟩
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (ht.le.trans hl.le)
    obtain ⟨D,_,_⟩ := exists_of_embedding s false e
    exact ⟨D,false,by simp,fun i ↦ by
      change w i + w i = _
      rw [hunequal ht.ne',two_mul]⟩

end ClassicalFPP.PolarRestriction.Frame
