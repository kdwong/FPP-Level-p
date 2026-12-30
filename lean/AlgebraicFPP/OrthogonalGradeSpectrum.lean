import AlgebraicFPP.OrthogonalGradeCentres
import AlgebraicFPP.UnitaryLabelledCharacter
import AlgebraicFPP.UnitarySlotSpectrum
import AlgebraicFPP.IntegralContents

/-! Block multiplicities at a positive grade in the full orthogonal Cartan. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {a b ε δ p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t
local notation "S₀" => planeSite α β ε δ

/-- The additional Cartan coordinate, when both dimensions are odd,
has compact content zero. -/
def fullPlaneContent (α : Weight a) (β : Weight b) (ε δ : ℕ) (t : ℝ) :
    FullIndex a b ε δ → ℝ :=
  Sum.elim (compactPlaneContent α β ε δ t) (fun _ ↦ 0)

namespace GradedRows

variable (R : GradedRows α β ε δ t z p q)
local notation "c₀" => fullPlaneContent α β ε δ t

def fullIndex (i : Fin p ⊕ Fin q) : FullIndex a b ε δ :=
  .inl (R.inclusion i)

theorem fullIndex_injective : Function.Injective R.fullIndex :=
  fun _ _ h ↦ R.inclusion.injective (Sum.inl.inj h)

theorem fullIndex_closed (hz : 0 < z) (x : Fin p ⊕ Fin q) (i : FullIndex a b ε δ)
    (he : (c₀) i = (c₀) (R.fullIndex x)) : i ∈ Set.range R.fullIndex := by
  cases i with
  | inr j => exact ((R.positive hz x).ne he).elim
  | inl i =>
    change (C₀) i = (C₀) (R.inclusion x) at he
    have hi : (G₀) i = z :=
      (congrArg (contentChainGrading (C₀)) he).trans (R.grade x)
    obtain ⟨j,rfl⟩ := (R.range_iff i).mpr hi
    exact ⟨j,rfl⟩

variable {R} {d : UnitaryBlockDatum p q} {r : ℝ}

/-- A labelled character on the unitary factor determines every
multiplicity at each compact centre of the component. -/
theorem Matches.spectrum (h : R.Matches d r) (hα : Antitone α) (hβ : Antitone β)
    (hz : 0 < z) (hd : d.IsValid) (v : FullIndex a b ε δ → ℝ)
    (hu : d.LabelledCharacter (fun x ↦ v (R.fullIndex x) + R.shift r)) (k : Fin d.length) :
    BlockSpectrum (c₀) v (d.block k) (R.shift r) := by
  obtain ⟨L⟩ := d.slot_labels (R.shift r) (c₀) v hd R.fullIndex
    R.fullIndex_injective (R.fullIndex_closed hz) (h.centres hα hβ hz hd) hu
  exact L.spectrum hd k

end GradedRows
end ClassicalFPP.SectionSix
