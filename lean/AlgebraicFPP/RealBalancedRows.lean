import SharedGK.Modules.Basic
import AlgebraicFPP.RealCharacterPairing
import AlgebraicFPP.RealBalancedLength
import ClassicalFPP.SectionNineRestrictionRows

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
open Rows

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}

open TypeBD
variable {n : ℕ}

/-- In the balanced case every plane is indexed by a positive
degree. The remaining positions have degree zero. -/
theorem real_planes_of_equal_lists (hm : Admissible N μ) (hn : N = 2*n)
    (hle : n ≤ N) (h : residualExponents μ u 0 = residualExponents μ u 1) :
    ∃ e : Fin n ≃ {i // 0 < realDegrees μ i},
      ∀ k, realDegrees μ (e k).val = restrictRow hle μ k := by
  have hc : column μ 1 = n := by
    have hbal : 2 * column μ 1 = N := by
      apply (balanced_iff_twice_column hm).mp
      rw [← realDegrees_even hm,← realDegrees_odd hm]
      have he := Fintype.card_congr (pair_real_characters h).choose
      simp only [RealPositions,Fintype.card_subtype] at he
      exact he
    omega
  have ht : n ≤ N - column μ 2 := by
    have := hm.2
    omega
  have hl : TypeBD.length μ = n := by
    unfold TypeBD.length
    omega
  let f (k : Fin n) : {i // 0 < realDegrees μ i} :=
    ⟨k.castLE ht, (below_column hm.1 1 _).mp (by simpa [hc] using k.isLt)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      exact Fin.ext (congrArg (fun y ↦ y.val.val) he)
    · rintro ⟨i,hi⟩
      have hi' := (below_column hm.1 1 (i.castLE (Nat.sub_le N (column μ 2)))).mpr hi
      refine ⟨⟨i.val,by simpa only [hc,Fin.val_castLE] using hi'⟩,?_⟩
      exact Subtype.ext (Fin.ext rfl)
  refine ⟨Equiv.ofBijective f hf, fun i ↦ ?_⟩
  rw [restrictRow,if_pos (by rw [hl]; exact i.isLt)]
  rfl

end ClassicalFPP.SectionNine
