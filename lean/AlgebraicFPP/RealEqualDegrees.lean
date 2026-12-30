import SharedGK.Modules.Basic
import AlgebraicFPP.RealBalancedRows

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

/-- The degree-one planes correspond bijectively to the even characters.
The odd character on each such plane has the same exponent. The formula
also records every degree greater than one without changing its position
among the positive degrees. -/
theorem real_paired_planes (hm : Admissible N μ) (hn : N = 2*n)
    (hle : n ≤ N) (h : residualExponents μ u 0 = residualExponents μ u 1) :
    ∃ (e : Fin n ≃ {i // 0 < realDegrees μ i})
      (f : {k // restrictRow hle μ k = 1} ≃ RealPositions μ 0),
      (∀ k, realDegrees μ (e k).val = restrictRow hle μ k) ∧
      ∀ i, u (f i).val = u (e i.val).val := by
  obtain ⟨e,he⟩ := real_planes_of_equal_lists hm hn hle h
  obtain ⟨q,hq⟩ := pair_real_characters h
  let d (i : {k // restrictRow hle μ k = 1}) : RealPositions μ 1 :=
    ⟨(e i.val).val,(he i.val).trans i.property⟩
  have hd : Function.Bijective d := by
    constructor
    · exact fun i j hij ↦ Subtype.ext (e.injective (Subtype.ext (congrArg (fun y : RealPositions μ 1 ↦ y.val) hij)))
    · intro i
      let p : {i // 0 < realDegrees μ i} :=
        ⟨i.val,by rw [i.property]; exact Nat.zero_lt_one⟩
      have hpi : restrictRow hle μ (e.symm p) = 1 := by
        rw [← he,e.apply_symm_apply]
        exact i.property
      refine ⟨⟨e.symm p,hpi⟩,Subtype.ext ?_⟩
      exact congrArg (fun y : {i // 0 < realDegrees μ i} ↦ y.val) (e.apply_symm_apply p)
  refine ⟨e,(Equiv.ofBijective d hd).trans q.symm,he,?_⟩
  intro i
  have hi := hq (q.symm (d i))
  rw [q.apply_symm_apply] at hi
  exact hi.symm

end ClassicalFPP.SectionNine
