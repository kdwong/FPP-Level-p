import ClassicalFPP.SphericalActiveDiagonalBlocks
import ClassicalFPP.SphericalActiveParabolic

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


/-- The defect of the two-weight equation is supported between the
active summands and their complement. -/
theorem grading_defect (i : Fin n) (Y : Full) (hY : Y ∈ triangular n T) :
    let H := direction T i
    let P := pairAxis T i
    let Z := ⁅H,⁅H,Y⁆⁆ - (⁅H,Y⁆ + ⁅H,Y⁆)
    ⁅P,⁅P,Z⁆⁆ = Z := by
  dsimp only
  have hn : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have cases' (j : I) : j = i.castSucc ∨ j = i.succ ∨ j ≠ i.castSucc ∧ j ≠ i.succ := by
    by_cases h : j = i.castSucc
    · exact .inl h
    by_cases k : j = i.succ
    · exact .inr (.inl k)
    exact .inr (.inr ⟨h,k⟩)
  ext a b
  have he (ha : a.1 = i.succ) (hb : b.1 = i.castSucc) : Y a b = 0 := by
    exact hY a b (by change ¬ a.1 ≤ b.1; rw [ha,hb]; exact not_le_of_gt Fin.castSucc_lt_succ)
  simp only [pairAxis,direction,add_lie,sub_lie,Matrix.add_apply,Matrix.sub_apply,axis_bracket]
  rcases cases' a.1 with ha|ha|⟨ha,ha'⟩ <;>
    rcases cases' b.1 with hb|hb|⟨hb,hb'⟩
  all_goals try rw [he ha hb]
  all_goals simp_all only [hn,hn.symm,if_true,if_false,eq_self_iff_true] <;> ring

theorem pairAxis_bracket_compress (i : Fin n) (Y : Full) :
    compress i ⁅pairAxis T i,Y⁆ = 0 := by
  rw [(pairAxis_supported i).compress_bracket,pairAxis_compress,Matrix.one_mul,
    Matrix.mul_one,sub_self]

/-- An automorphism fixing the sum of the active projections transports
the positive grading equation after passage to the two active blocks. -/
theorem transported_grading (i : Fin n) (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (he : e (pairAxis T i) = pairAxis T i)
    (hs : Supported i (e (direction T i))) (Y : Full) (hY : Y ∈ triangular n T) :
    let X := compress i (e (direction T i))
    let A := compress i (e Y)
    X * (X*A-A*X) - (X*A-A*X) * X = (X*A-A*X) + (X*A-A*X) := by
  have h := congrArg (fun Z ↦ compress i (e Z)) (grading_defect i Y hY)
  rw [e.map_lie,he,pairAxis_bracket_compress,map_sub,map_sub,map_add,map_add,
    e.map_lie,e.map_lie,hs.compress_bracket,hs.compress_bracket] at h
  exact sub_eq_zero.mp h.symm

end ClassicalFPP.SectionNine.ActiveBlock
