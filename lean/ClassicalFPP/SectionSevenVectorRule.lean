import ClassicalFPP.SectionSevenCompactNeighbor
import ClassicalFPP.SectionSevenPairCoroot
import ClassicalFPP.SectionSevenPairEstimate

/-! The vector tensor rule for two genuine orthogonal rows,
including the terminal negative half in type D and the zero weight
of either odd defining representation. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {α : Weight a} {β : Weight b} {w : Fin a → ℤ} {w' : Fin b → ℤ}

theorem shifted_weight (hw : Neighbor ε α w) (hw' : Neighbor δ β w') :
    ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ Y : D.h, ⁅((Y : P.k) : 𝔤),u⁆ =
      (shiftedRows (e₀) w w' - spinRows (e₀) α β) Y • u := by
  obtain ⟨i,j,he⟩ := shift_coordinates (e₀) hw hw'
  obtain ⟨u,hp,hu,hw⟩ := signature_noncompact_weight (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD (.inl i) (.inr j) (by change true ≠ false; decide)
  refine ⟨u,hp,hu,fun Y ↦ ?_⟩
  rw [hw,he,chosen_coordinates P hθ D hD]
  rfl

theorem shifted_bounds (hε : ε ≤ 1) (hδ : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (ha : Antitone α) (hb : Antitone β) (hw : Neighbor ε α w) (hw' : Neighbor δ β w')
    (γ : D.h.root) (hp : 0 < (γ.1 D.positiveElement).re) :
    0 ≤ (shiftedRows (e₀) w w' (D.coroot γ)).re ∧
    ∀ (t : ℂ) (z : 𝔤), z ∈ P.p → z ≠ 0 → ⁅((D.coroot γ : P.k) : 𝔤),z⁆ = t • z →
      t.re < (spinRows (e₀) α β (D.coroot γ)).re + 2 := by
  rw [hpos] at hp
  have hγ := signature_positive_coroot P hθ D hD hε hδ γ hp
  obtain ⟨h₀,h₁⟩ := pair_estimate (e₀) ha hb hw hw' (D.coroot γ) hγ
  refine ⟨h₀,fun t z hz hn ht ↦ ?_⟩
  obtain ⟨i,j,hij,e⟩ := signature_noncompact_spectrum (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD (D.coroot γ) t z hz hn ht
  rw [e,chosen_coordinates P hθ D hD]
  exact h₁ i j hij

theorem standardSpinVectorRule (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = T₀)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ x : ℂ ⊗[ℝ] A₀, x * x = x → x = 0 ∨ x = 1) :
    SpinVectorRule (e₀) ε δ := by
  intro α β μ ha hb hμ w w' hw hw'
  have hs := shifted_weight P hθ D hD hw hw'
  have he : spinRows (e₀) α β + (shiftedRows (e₀) w w' - spinRows (e₀) α β) =
      shiftedRows (e₀) w w' := by abel
  have h := compact_neighbor D hA hconn μ hμ hs (by
    rw [he]
    exact shifted_bounds P hθ D hD hε hδ hpos ha hb hw hw')
  rwa [he] at h

end ClassicalFPP.SectionSeven
