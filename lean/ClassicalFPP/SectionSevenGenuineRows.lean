import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSevenPairCoroot
import ClassicalFPP.SectionSevenCompactRows

/-! The half-integral compact rows of a genuine Harish--Chandra
module in the signature Cartan. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 2850000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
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
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)

include C in
theorem signature_row_bounds (hpos : D.positiveElement = T₀)
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) :
    ((∀ i j : Fin a, i < j → |((e₀).repr χ (.inl j)).re| ≤ ((e₀).repr χ (.inl i)).re) ∧
      (ε = 1 → ∀ i, 0 ≤ ((e₀).repr χ (.inl i)).re)) ∧
    ((∀ i j : Fin b, i < j → |((e₀).repr χ (.inr j)).re| ≤ ((e₀).repr χ (.inr i)).re) ∧
      (δ = 1 → ∀ i, 0 ≤ ((e₀).repr χ (.inr i)).re)) := by
  have roots : Set.range (fun γ : D.h.root ↦ γ.1.toLinear) =
      compactRowCoordinateRoots (Fin ε) (fun i ↦ e₀ (.inl i)) ∪
      compactRowCoordinateRoots (Fin δ) (fun k ↦ e₀ (.inr k)) := by
    rw [chosen_basis_eq P hθ D hD]
    exact signature_chosen_compact_roots (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
  have hc := compact_coroot_proportional (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
  have hleft : compactRowCoordinateRoots (Fin ε) (fun i ↦ e₀ (.inl i)) ⊆
      Set.range (fun γ : D.h.root ↦ γ.1.toLinear) := by rw [roots]; exact Set.subset_union_left
  have hright : compactRowCoordinateRoots (Fin δ) (fun i ↦ e₀ (.inr i)) ⊆
      Set.range (fun γ : D.h.root ↦ γ.1.toLinear) := by rw [roots]; exact Set.subset_union_right
  constructor
  · have hp : ∀ i, 0 < (e₀ (.inl i) D.positiveElement).re := by
      rw [hpos,chosen_basis_eq P hθ D hD]
      exact signatureChosenPositiveElement_first_pos (Fin ε) (Fin δ) P D hθ hD
    have hs : StrictAnti fun i ↦ (e₀ (.inl i) D.positiveElement).re := by
      rw [hpos,chosen_basis_eq P hθ D hD]
      exact signatureChosenPositiveElement_first_strictAnti (Fin ε) (Fin δ) P D hθ hD
    exact compact_row_bounds C (e₀) (ε := ε) Sum.inl Sum.inl_injective
      hχ hp hs hleft hc
  have hp : ∀ i, 0 < (e₀ (.inr i) D.positiveElement).re := by
    rw [hpos,chosen_basis_eq P hθ D hD]
    exact signatureChosenPositiveElement_second_pos (Fin ε) (Fin δ) P D hθ hD
  have hs : StrictAnti fun i ↦ (e₀ (.inr i) D.positiveElement).re := by
    rw [hpos,chosen_basis_eq P hθ D hD]
    exact signatureChosenPositiveElement_second_strictAnti (Fin ε) (Fin δ) P D hθ hD
  exact compact_row_bounds C (e₀) (ε := δ) Sum.inr Sum.inr_injective
    hχ hp hs hright hc

include C in
theorem signed_genuine_rows (hε : ε ≤ 1) (hδ : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (R : SpinTorus D (Basis.ofEquivFun (coords))) (hg : R.Genuine X)
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction) {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) :
    (∃ α, SignedSpinRow ε (fun i ↦ (e₀).repr χ (.inl i)) α) ∧
    (∃ β, SignedSpinRow δ (fun j ↦ (e₀).repr χ (.inr j)) β) := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩ := signature_row_bounds P hθ D hD C hpos hχ
  obtain ⟨m,hm,he⟩ := R.half_integral hg ho hχ
  have h (i : Fin a ⊕ Fin b) : ∃ n : ℤ, Odd n ∧ (e₀).repr χ i = (n : ℂ)/2 := by
    refine ⟨m i,hm i,?_⟩
    change (Basis.ofEquivFun (coords)).dualBasis.repr χ i = _
    rw [Basis.dualBasis_repr,he]
  exact ⟨signed_spin_row hε (fun i ↦ h (.inl i)) ha ha',
    signed_spin_row hδ (fun i ↦ h (.inr i)) hb hb'⟩

include C in
theorem oriented_genuine_rows (hε : ε ≤ 1) (hδ : δ ≤ 1) (hpos : D.positiveElement = T₀)
    (R : SpinTorus D (Basis.ofEquivFun (coords))) (hg : R.Genuine X)
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction) (hor : OrientedHighest (e₀) ε δ μ) :
    ∃ α β, Antitone α ∧ Antitone β ∧ D.IsHighestWeight μ (spinRows (e₀) α β) := by
  obtain ⟨χ,hχ,h₁,h₂⟩ := hor
  obtain ⟨⟨α,ha⟩,⟨β,hb⟩⟩ := signed_genuine_rows P hθ D hD C hε hδ hpos R hg ho hχ
  exact ⟨α,β,ha.1,hb.1,(signed_rows_eq_spin (e₀) ha hb h₁ h₂) ▸ hχ⟩

end ClassicalFPP.SectionSeven
