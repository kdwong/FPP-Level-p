import ClassicalFPP.SectionThreeGapTransfer
import ClassicalFPP.UnitaryBlockCharacters
import Mathlib.Data.Finset.Sort

/-! Spectral separation about an arbitrary central translation, with the
ordered enumeration constructed from the actual block spectrum. -/

noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}

/-- Absence of directional witnesses confines the translated actual
spectrum of a fundamental unitary datum to its positive high component
or its low absolute component. No enumeration is an additional premise. -/
theorem unitary_translated_spectral_separation
    (U : UnitarySignatureContext P p q) (hfund : U.FundamentalGapStatement)
    (d : UnitaryBlockDatum p q)
    (H : (U.representation d).InvariantHermitianForm U.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hlowest : U.IsLowest d d.lowestWeight) (hpos : U.PositiveOn d H d.lowestWeight)
    (hno : ∀ ε i j, ¬ U.DirectionalWitness d H ε i j)
    {δ ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hgap : ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ ∨ h ≤ |x - δ|)
    (hpositive : ∃ x ∈ d.spectrum, 0 < x - δ) :
    (∀ x ∈ d.spectrum, h ≤ x - δ) ∨ ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ := by
  let E := d.signedCoordinateList.toFinset
  have hE (x : ℝ) : x ∈ E ↔ x ∈ d.spectrum :=
    List.mem_toFinset.trans (d.mem_signedCoordinateList_iff x)
  have hne : E.Nonempty := by
    obtain ⟨x, hx, _⟩ := hpositive
    exact ⟨x, (hE x).mpr hx⟩
  let m := E.card - 1
  have hcard : E.card = m + 1 := by have := Finset.card_pos.mpr hne; dsimp [m]; omega
  let e : Fin (m + 1) ≃o E := E.orderIsoOfFin hcard
  let s : Fin (m + 1) → ℝ := fun i ↦ e i
  have hs : Monotone s := e.monotone
  have hspectrum (x : ℝ) : x ∈ d.spectrum ↔ ∃ i, s i = x := by
    constructor
    · intro hx
      let y : E := ⟨x, (hE x).mpr hx⟩
      exact ⟨e.symm y, congrArg Subtype.val (e.apply_symm_apply y)⟩
    · rintro ⟨i, rfl⟩
      exact (hE _).mp (e i).property
  have hstep := U.spectral_steps_le_one_of_no_directional_witness
    hfund d H hd hchain hH hlowest hpos hno s hs hspectrum
  have hallowed (i : Fin (m + 1)) :
      s i - δ ≤ -h ∨ (-ℓ ≤ s i - δ ∧ s i - δ ≤ ℓ) ∨ h ≤ s i - δ := by
    rcases hgap (s i) ((hspectrum _).mpr ⟨i, rfl⟩) with hl | hh
    · exact Or.inr (Or.inl (abs_le.mp hl))
    · by_cases hp : 0 ≤ s i - δ
      · exact Or.inr (Or.inr (by simpa only [abs_of_nonneg hp] using hh))
      · exact Or.inl (by rw [abs_of_neg (lt_of_not_ge hp)] at hh; linarith)
  have htranslated (i : Fin m) : |(s i.succ - δ) - (s i.castSucc - δ)| ≤ 1 := by
    convert hstep i using 1 <;> congr 1 <;> ring
  have hp : ∃ i, 0 < s i - δ := by
    obtain ⟨x, hx, hp⟩ := hpositive
    obtain ⟨i, rfl⟩ := (hspectrum x).mp hx
    exact ⟨i, hp⟩
  rcases SectionThree.signed_spectral_separation (fun i ↦ s i - δ)
      hℓ hwidth hallowed htranslated hp with hu | hl
  · left
    intro x hx
    obtain ⟨i, rfl⟩ := (hspectrum x).mp hx
    exact hu i
  · right
    intro x hx
    obtain ⟨i, rfl⟩ := (hspectrum x).mp hx
    exact hl i

end ClassicalFPP.SectionFour
