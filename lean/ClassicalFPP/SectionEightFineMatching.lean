import ClassicalFPP.SectionEightFineTraceComparison
import AlgebraicFPP.Symplectic.RowInvolution

/-! Pairing the opposite compact rows on each signed content space, with the actual orthogonal centre. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.SectionEight
variable {n : ℕ} (S : Sites (Fin n))
open SectionFour SectionFive
local notation "p₁" => Finset.card (contentLevelIndexSet (Sites.orientation S) 1)
local notation "q₁" => Finset.card (contentLevelIndexSet (Sites.orientation S) (-1))
local notation "t₁" => contentLevelIndex (Sites.orientation S) 1
local notation "b₁" => contentNegativeLevelIndex (Sites.orientation S) 1
local notation "I₁" => Fin p₁ ⊕ Fin q₁
namespace Sites
local notation "α₁" => Sites.upperRow S
local notation "β₁" => Sites.lowerRow S
local notation "r₁" => Sites.fineRows S
local notation "c₁" => Rows.labels (α₁) (β₁)
open SymplecticSum SectionSix
local notation "d₁" => Sites.signedContent S
local notation "s₁" => Sites.orientation S

open PolarRestriction

theorem orientedLowest_same (ho : StrictAnti S.val) (u v : Fin n)
    (h : S.content u = S.content v) (hs : side (S.fineAxis u) = side (S.fineAxis v)) :
    S.orientedLowest u = S.orientedLowest v := by
  obtain ⟨i,rfl⟩ := (r₁).surjective u
  obtain ⟨j,rfl⟩ := (r₁).surjective v
  rw [S.fine_side,S.fine_side] at hs
  have he : (c₁) i = (c₁) j := by rw [S.fine_labels ((r₁) i),S.fine_labels ((r₁) i),h]
  rw [S.orientedLowest_rows ((r₁) i) ho,S.orientedLowest_rows ((r₁) i) ho,
    Rows.weight_same (S.upperRow_antitone ho) (S.lowerRow_antitone ho) he hs]

theorem fine_matching (ho : StrictAnti S.val) (x : ℝ) {m : ℕ} [Nonempty (Fin m)]
    (e : Fin m ≃ {i // S.content i = x}) :
    ∃ (D : Frame (fun i ↦ side (S.fineAxis (e i).val))) (b : Bool),
      (b = true → ∀ i, D.mate i ≠ i) ∧
        ∀ i, S.orientedLowest (e i).val + S.orientedLowest (e (D.permutation b i)).val =
          2 * (S.fineCentre x : ℂ) := by
  let k := (e (Classical.arbitrary (Fin m))).val
  let y := x + S.fineOffset k - 1
  let f : {i // (c₁) i = y} ≃ {i // S.content i = x} :=
    (r₁).subtypeEquiv (fun i ↦ by simp [S.fine_labels k,y])
  let t := e.trans f.symm
  have ht (i : Fin m) : (r₁) (t i).val = (e i).val :=
    congrArg Subtype.val (f.apply_symm_apply (e i))
  have hs : (fun i ↦ side (S.fineAxis (e i).val)) = fun i ↦ Rows.side (t i).val := by
    funext i
    rw [← ht i,S.fine_side]
  rw [hs]
  obtain ⟨R,b,hb,hw⟩ := Rows.choose (α := α₁) (β := β₁) (x := y) t
    (S.upperRow_antitone ho) (S.lowerRow_antitone ho)
  refine ⟨R,b,hb,fun i ↦ ?_⟩
  have hm := S.fine_centre_eq k (t i).val
  rw [ht i,(e i).property,(t i).property] at hm
  rw [← ht i,← ht (R.permutation b i),S.orientedLowest_rows k ho,S.orientedLowest_rows k ho,hm]
  push_cast
  linear_combination hw i

end Sites

end ClassicalFPP.SectionEight
