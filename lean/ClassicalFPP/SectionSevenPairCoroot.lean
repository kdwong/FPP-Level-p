import ClassicalFPP.SectionSevenTraceCoroot
import ClassicalFPP.SectionSevenRowCoroot
import ClassicalFPP.SectionSixStandardCompactPositive

/-! Identification of the positive compact coroots in the original
signature Cartan for the chosen chamber. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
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

theorem chosen_basis_eq : (⇑(e₀)) = (wt) :=
  funext (signatureChosenCompactDualBasis_apply (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

theorem chosen_coordinates (Y : D.h) : coords Y = fun j ↦ e₀ j Y := by
  rw [chosen_basis_eq P hθ D hD]
  rfl

theorem signature_positive_coroot (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (γ : D.h.root) (hp : 0 < (γ.1 (T₀)).re) :
    RowCoroot (e₀) Sum.inl ε (D.coroot γ) ∨ RowCoroot (e₀) Sum.inr δ (D.coroot γ) := by
  have hr : γ.1.toLinear ∈
      compactRowCoordinateRoots (Fin ε) (fun i ↦ e₀ (.inl i)) ∪
      compactRowCoordinateRoots (Fin δ) (fun k ↦ e₀ (.inr k)) := by
    rw [chosen_basis_eq P hθ D hD, ← signature_chosen_compact_roots]
    exact ⟨γ,rfl⟩
  have hc := compact_coroot_proportional (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD γ
  rcases hr with h | h
  · refine Or.inl (row_coroot (e₀) Sum.inl hε Sum.inl_injective
      (T₀) (D.coroot γ) γ.1.toLinear ?_ ?_ h hp (D.coroot_normalized γ) hc)
    · rw [chosen_basis_eq P hθ D hD]
      exact signatureChosenPositiveElement_first_pos (Fin ε) (Fin δ) P D hθ hD
    rw [chosen_basis_eq P hθ D hD]
    exact signatureChosenPositiveElement_first_strictAnti (Fin ε) (Fin δ) P D hθ hD
  refine Or.inr (row_coroot (e₀) Sum.inr hδ Sum.inr_injective
    (T₀) (D.coroot γ) γ.1.toLinear ?_ ?_ h hp (D.coroot_normalized γ) hc)
  · rw [chosen_basis_eq P hθ D hD]
    exact signatureChosenPositiveElement_second_pos (Fin ε) (Fin δ) P D hθ hD
  rw [chosen_basis_eq P hθ D hD]
  exact signatureChosenPositiveElement_second_strictAnti (Fin ε) (Fin δ) P D hθ hD

end ClassicalFPP.SectionSeven
