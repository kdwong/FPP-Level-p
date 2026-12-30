import AlgebraicFPP.UnitarySymmetricCharacter
import AlgebraicFPP.RestrictDifferences
import AlgebraicFPP.OrthogonalGradeSpectrum

/-! Symmetry of the labelled split exponents on one complete
positive interval, after the common determinant translation. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFive.SiegelBlocks
open ClassicalFPP.SectionFive (quaternionicUnitaryWeight quaternionicContentCoordinates)
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix.GradedRows

variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {r : ℝ}
  {ρ : Weight p} {σ : Weight q}
  (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hρ : Antitone ρ) (hσ : Antitone σ)
  (hr : ∀ d : UnitaryBlockDatum p q, d.lowestWeight = quaternionicUnitaryWeight ρ σ →
    R.Matches d r)
local notation "c₀" => fullPlaneContent α β ε δ t
local notation "c₁" => quaternionicContentCoordinates ρ σ

include hα hβ hz hρ hσ hr

theorem translated_centre (j : Fin p ⊕ Fin q) :
    (c₀) (R.fullIndex j) + R.shift r - offset p q = (c₁) j := by
  obtain ⟨d,hd⟩ := exists_oriented hρ hσ
  have hv := hd.valid hρ hσ
  have hw := hd.lowest hρ hσ
  change compactPlaneContent α β ε δ t (R.inclusion j) + _ - _ = _
  rw [(hr d hw).centres hα hβ hz hv,sub_add_cancel,coordinate ρ σ hv hw] <;> rfl

theorem translated_datum (v : FullIndex a b ε δ → ℝ)
    (hs : SymmetricDifferences (c₀) (fun i ↦ v i - (c₀) i)) :
    ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ d.lowestWeight = quaternionicUnitaryWeight ρ σ ∧
      d.LabelledCharacter (fun j ↦ v (R.fullIndex j) + R.shift r) := by
  have he := translated_centre hα hβ hz hρ hσ hr
  refine unitary_datum_of_symmetry hρ hσ _ ?_
  let e : Fin p ⊕ Fin q ↪ FullIndex a b ε δ := ⟨R.fullIndex,R.fullIndex_injective⟩
  have hd (i : Fin p ⊕ Fin q) :
      v (R.fullIndex i) + R.shift r - offset p q - (c₁) i =
        v (R.fullIndex i) - (c₀) (R.fullIndex i) := by
    rw [← he]
    ring
  have hn (i : Fin p ⊕ Fin q) : (c₀) (R.fullIndex i) ≠ 0 := (R.positive hz i).ne'
  intro F _
  let G (x y : ℝ) := if x = 0 then 0 else F (x + R.shift r - offset p q) y
  have h := hs.restrict e (R.fullIndex_closed hz) G (by simp [G])
  simpa only [e,Function.Embedding.coeFn_mk,Function.comp_apply,G,if_neg (hn _),he,hd] using h

end ClassicalFPP.SectionSix.GradedRows
