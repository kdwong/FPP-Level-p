import AlgebraicFPP.OrthogonalPlaneSigns
import ClassicalFPP.SectionSixStandardVectorRule

/-! The vector tensor rule in the coordinates of either orientation. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSeven ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionSix

section
variable {a b ε δ : ℕ} {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} (D : CompactWeightData P)
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
  (ξ : D.h → Fin a ⊕ Fin b → ℂ) (hξ : ∀ Y, ξ Y = fun j ↦ e j Y)
  (s : PlaneSigns a b ε δ)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "e₁" => s.basis e

include hξ in
theorem integralVectorRule_of_rows
    (hroot : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      RowCoroot e Sum.inl ε (D.coroot γ) ∨ RowCoroot e Sum.inr δ (D.coroot γ))
    (hprop : ∀ γ : D.h.root, ∃ c : ℂ, ∀ i, e i (D.coroot γ) =
      c * e.repr (γ.1.toLinear : Dual ℂ D.h) i)
    (hweight : ∀ i j : J, color i ≠ color j →
      ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ T : D.h, ⁅((T : P.k) : 𝔤),u⁆ =
        (signatureCartanDiagonalCoordinate (ξ T) i - signatureCartanDiagonalCoordinate (ξ T) j) • u)
    (hspec : ∀ (T : D.h) (t : ℂ) (x : 𝔤), x ∈ P.p → x ≠ 0 → ⁅((T : P.k) : 𝔤),x⁆ = t • x →
      ∃ i j : J, color i ≠ color j ∧ t =
        signatureCartanDiagonalCoordinate (ξ T) i - signatureCartanDiagonalCoordinate (ξ T) j)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ x : ℂ ⊗[ℝ] A₀, x * x = x → x = 0 ∨ x = 1) :
    OrthogonalVectorRule (e₁) ε δ := by
  intro α β μ ha hb hμ w w' hw hw'
  have hs : ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ Y : D.h, ⁅((Y : P.k) : 𝔤),u⁆ =
      (signedRows (e₁) w w' - integralRows (e₁) α β) Y • u := by
    obtain ⟨i,j,he⟩ := integral_shift_coordinates (e₁) hw hw'
    obtain ⟨u,hp,hu,hu'⟩ := hweight (s.axes (.inl i)) (s.axes (.inr j))
      (by rw [s.color,s.color]; change true ≠ false; decide)
    refine ⟨u,hp,hu,fun Y ↦ ?_⟩
    rw [hu',he,hξ,s.diagonal e Y (.inl i),s.diagonal e Y (.inr j)]
    rfl
  have he : integralRows (e₁) α β + (signedRows (e₁) w w' - integralRows (e₁) α β) =
      signedRows (e₁) w w' := by abel
  rw [← he]
  apply compact_neighbor_of_tests D hA hconn μ hμ hs
  intro γ hp m hm
  have hγ := s.coroot e _ (hroot γ hp)
  have hc : ∃ c : ℂ, ∀ i, (e₁) i (D.coroot γ) = c * (e₁).repr (γ.1.toLinear : Dual ℂ D.h) i := by
    obtain ⟨c,hc⟩ := hprop γ
    refine ⟨c,fun i ↦ ?_⟩
    rw [s.apply, s.repr, hc]
    rcases i with i|j
    · cases h : s.top.flip i <;> simp [PlaneSigns.units,RowSigns.unit,h,Units.smul_def]
    cases h : s.bottom.flip j <;> simp [PlaneSigns.units,RowSigns.unit,h,Units.smul_def]
  obtain ⟨Z,hZ⟩ := integral_pair_test (e₁) ha hb hw hw' (D.coroot γ)
    γ.1.toLinear (D.coroot_normalized γ) hc hγ m hm
  refine ⟨Z,fun t z hz hn ht ↦ ?_⟩
  obtain ⟨i,j,hij,et⟩ := hspec Z t z hz hn ht
  rw [et,hξ]
  have h := hZ (s.axes i) (s.axes j) (by rwa [s.color,s.color])
  rw [s.diagonal_reverse e Z i,s.diagonal_reverse e Z j] at h
  exact h

end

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

variable (s : PlaneSigns a b ε δ)

local notation "e₁" => s.basis (e₀)

theorem signed_integralVectorRule (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = T₀)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ x : ℂ ⊗[ℝ] A₀, x * x = x → x = 0 ∨ x = 1) :
    OrthogonalVectorRule (e₁) ε δ := by
  refine integralVectorRule_of_rows D (e₀) (coords) (chosen_coordinates P hθ D hD)
    s ?_ (compact_coroot_proportional (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
      (signature_noncompact_weight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
      (signature_noncompact_spectrum (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) hA hconn
  rw [hpos]
  exact signature_positive_coroot P hθ D hD hε hδ

end ClassicalFPP.SectionSix
