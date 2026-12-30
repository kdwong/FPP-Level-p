import AlgebraicFPP.UnitaryChainSigns
import AlgebraicFPP.OrthogonalGradeCentres
import ClassicalFPP.SectionSevenChains
import ClassicalFPP.SectionEightBlockEntries

/-! The same positive component on the integral and half-integral lattices. -/

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {a b ε δ p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t
local notation "S₀" => planeSite α β ε δ

namespace GradedRows
open ClassicalFPP.SectionSeven
variable {d : UnitaryBlockDatum p q} {r : ℝ}
  {v : FullIndex a b ε δ → ℝ}

/-- Each signed parameter occurs in the full Cartan, with its prescribed
content. This includes a possible unpaired entry of a trapezoid. -/
theorem spectrum {c : FullIndex a b ε δ → ℝ} {s : ℝ}
    (hs : ∀ k, BlockSpectrum c v (d.block k) s) :
    ∀ x ∈ d.spectrum, ∃ i, v i = x - s := by
  rintro x ⟨k,hk⟩
  obtain ⟨i,_,hi⟩ := SectionEight.block_entry (hs k) x hk
  exact ⟨i,hi⟩

section
variable {R : GradedRows α β ε δ 0 z p q}
  (h : R.Matches d r) (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z) (hd : d.IsValid)

def Matches.integralPosition : ChainPosition α β ε δ d (R.shift r) where
  top := R.top
  bottom := R.bottom
  shift := r
  top_site := h.top
  bottom_site := h.bottom
  top_content i := h.centres hα hβ hz hd (.inl i)
  bottom_content j := h.centres hα hβ hz hd (.inr j)
  positive := h.block_positive hα hβ hz hd
  top_maximal i j hj hij :=
    (R.top_range _).mpr (R.maximal hz (.inl i) (.inl j) hj hij)
  bottom_maximal i j hj hij :=
    (R.bottom_range _).mpr (R.maximal hz (.inr i) (.inr j) hj hij)

variable (hne : ∃ i, planeGrade α β ε δ 0 i = z)
  (hs : ∀ k, BlockSpectrum (integralContents α β ε δ) v (d.block k) (R.shift r))
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {M : GKCoordinates (ℂ ⊗[ℝ] A) g} [M.Presentation]
  (F : UnitarySignatureContext M p q) (hF : F.ChainSigns)
  (H : (F.representation d).InvariantHermitianForm F.conjugation)
  (hH : F.Normalized d H)

def Matches.integralChain : PositiveChain α β ε δ v where
  p := p
  q := q
  d := d
  valid := hd
  fundamental := h.fundamental hα hβ hz hd hne
  s := R.shift r
  rows := h.integralPosition hα hβ hz hd
  spectrum := spectrum hs
  A := A
  g := g
  pair := M
  F := F
  unitary := hF
  H := H
  normalized := hH

end

section
variable {R : GradedRows α β ε δ (1 / 2) z p q}
  (h : R.Matches d r) (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z) (hd : d.IsValid)

def Matches.spinPosition : Position α β ε δ d (R.shift r) where
  top := R.top
  bottom := R.bottom
  shift := r
  top_site := h.top
  bottom_site := h.bottom
  top_content i := h.centres hα hβ hz hd (.inl i)
  bottom_content j := h.centres hα hβ hz hd (.inr j)
  positive := h.block_positive hα hβ hz hd
  top_maximal i j hj hij :=
    (R.top_range _).mpr (R.maximal hz (.inl i) (.inl j) hj hij)
  bottom_maximal i j hj hij :=
    (R.bottom_range _).mpr (R.maximal hz (.inr i) (.inr j) hj hij)

variable (hne : ∃ i, planeGrade α β ε δ (1 / 2) i = z)
  (hs : ∀ k, BlockSpectrum (contents α β ε δ) v (d.block k) (R.shift r))
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {M : GKCoordinates (ℂ ⊗[ℝ] A) g} [M.Presentation]
  (F : UnitarySignatureContext M p q) (hF : F.ChainSigns)
  (H : (F.representation d).InvariantHermitianForm F.conjugation)
  (hH : F.Normalized d H)

def Matches.spinChain : Chain α β ε δ v where
  p := p
  q := q
  d := d
  valid := hd
  fundamental := h.fundamental hα hβ hz hd hne
  s := R.shift r
  rows := h.spinPosition hα hβ hz hd
  spectrum := spectrum hs
  A := A
  g := g
  pair := M
  F := F
  unitary := hF
  H := H
  normalized := hH

end

end GradedRows
end ClassicalFPP.SectionSix
