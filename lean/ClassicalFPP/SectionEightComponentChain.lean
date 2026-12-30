import ClassicalFPP.SectionEightUnitaryCentres
import ClassicalFPP.SectionEightBlockEntries

/-! The chain attached to the unitary representation at a prescribed positive grade. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace ClassicalFPP.SectionEight
open SectionFour
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "top₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "bot₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
namespace Sites
open SectionSix
variable (ha : 0 < a) (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card) (δ : ℝ) (hB : B.IsValid)
  (ht : ∀ i, (S.radius (contentLevelIndex S.unitaryGrade a i) : ℝ) / 2 =
    unitaryTopSite B.lowestWeight i + δ)
  (hb : ∀ j, (S.radius (contentNegativeLevelIndex S.unitaryGrade a j) : ℝ) / 2 =
    unitaryBottomSite B.lowestWeight j + δ)
  (hne : ∃ i, |S.unitaryGrade i| = a)
  {d : ℕ} {v w : Fin n → ℝ}
  (hv : ∀ i, |v i| = |w i| ∧ (0 < Longest.height S d i → v i = w i))
  (hs : ∀ k, BlockSpectrum S.content w (B.block k) (S.componentShift a ha δ))
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {M : GKCoordinates (ℂ ⊗[ℝ] A) g} [M.Presentation]
  (F : UnitarySignatureContext M (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card)
  (hF : F.ChainSigns) (H : (F.representation B).InvariantHermitianForm F.conjugation)
  (hH : F.Normalized B H)

/-- The two signed rows, their actual exponents and the unitary
representation determine a positive chain. -/
def componentChain : PositiveChain S d v where
  p := p₀
  q := q₀
  B := B
  valid := hB
  fundamental := S.component_isFundamental a ha B δ hB ht hb hne
  s := S.componentShift a ha δ
  rows := S.componentRows a ha B δ hB ht hb
  placement := block_placement hv hs
  A := A
  g := g
  pair := M
  F := F
  unitary := hF
  H := H
  normalized := hH

theorem component_contains (i : Fin n) (hi : |S.unitaryGrade i| = a)
    (hp : 0 < Longest.height S d i) :
    (S.componentChain a ha B δ hB ht hb hne hv hs F hF H hH).Contains i := by
  obtain ⟨h₁,h₂⟩ := S.component_centres a ha B δ hB ht hb
  have he : ∃ k, S.content i = (B.block k).content - S.componentShift a ha δ := by
    rcases (abs_eq ha.le).mp hi with hi|hi
    · obtain ⟨j,rfl⟩ := (S.top_level a i).mpr hi
      exact ⟨_,h₁ j⟩
    obtain ⟨j,rfl⟩ := (S.bottom_level a i).mpr hi
    exact ⟨_,h₂ j⟩
  obtain ⟨k,hk⟩ := he
  refine ⟨k,hk,?_⟩
  change Belongs (B.block k) (v i + S.componentShift a ha δ)
  rw [(hv i).2 hp]
  exact (hs k).entry i hk

theorem positive_grade {d : ℕ} {i : Fin n} (h : 0 < Longest.height S d i) :
    0 < |S.unitaryGrade i| := by
  apply abs_pos.mpr
  rw [S.unitaryGrade_ne_zero]
  intro hz
  simp [Longest.height,hz,contract] at h

end Sites

end ClassicalFPP.SectionEight
