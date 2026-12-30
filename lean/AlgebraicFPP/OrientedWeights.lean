import SharedGK.Modules.Basic
import AlgebraicFPP.HCForms
import AlgebraicFPP.OrthogonalRows
import AlgebraicFPP.OrthogonalPlaneSigns

/-! Integral and genuinely half-integral highest weights for either
orientation of each even orthogonal factor. The Cartan, the module
and the system of positive compact roots remain fixed. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven

namespace RowSigns

variable {n ε : ℕ} {x : Fin n → ℂ} (s : RowSigns n ε)

theorem spin {α : Weight n} (h : SignedSpinRow ε x α) :
    SignedSpinRow ε (fun i ↦ (s.unit i)⁻¹ • x i) α := by
  refine ⟨h.1,fun i ↦ ?_⟩
  dsimp only
  rw [inverse_apply]
  split
  · rename_i hf
    rcases h.2 i with he | ⟨_,_,he⟩
    · exact .inr ⟨(s.terminal i hf).1,(s.terminal i hf).2,congrArg Neg.neg he⟩
    exact .inl (by rw [he,neg_neg])
  exact h.2 i

theorem integral (m : Fin n → ℤ) (he : ε ≤ 1) (hm : ∀ i, x i = (m i : ℂ))
    (hd : ∀ i j : Fin n, i < j → |(x j).re| ≤ (x i).re)
    (ho : ε = 1 → ∀ i, 0 ≤ (x i).re) :
    ∃ α : Weight n, Antitone α ∧ ∀ i, ((along ε x).unit i)⁻¹ • x i = (α i : ℂ) := by
  let r := along ε x
  obtain ⟨hd',ho'⟩ := r.row_bounds x hd ho
  refine integral_row _ (fun i ↦ if r.flip i then -m i else m i)
    he ?_ hd' ho' (oriented ε x)
  intro i
  rw [inverse_apply,hm]
  split <;> simp

end RowSigns

namespace PlaneSigns

variable {a b ε δ : ℕ}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) {χ : Dual ℂ D.h}

theorem spin_eq {α : Weight a} {β : Weight b}
    (ha : SignedSpinRow ε (fun i ↦ e.repr χ (.inl i)) α)
    (hb : SignedSpinRow δ (fun j ↦ e.repr χ (.inr j)) β) :
    χ = spinRows ((along e ε δ χ).basis e) α β := by
  let s := along e ε δ χ
  apply signed_rows_eq_spin (s.basis e) (ε := ε) (δ := δ)
  · simp only [repr]
    exact s.top.spin ha
  · simp only [repr]
    exact s.bottom.spin hb
  · simp only [repr]
    exact RowSigns.oriented ε (fun i ↦ e.repr χ (.inl i))
  simp only [repr]
  exact RowSigns.oriented δ (fun i ↦ e.repr χ (.inr i))

end PlaneSigns

variable {a b ε δ : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

include C in
/-- Integrality is needed only on the chosen compact type. -/
theorem integral_rows_of_weight (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    {μ : CompactType A₀} {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ)
    (m : (Fin a ⊕ Fin b) → ℤ) (hm : ∀ i, χ ((B₀) i) = (m i : ℂ)) :
    ∃ s : PlaneSigns a b ε δ, ∃ α β, Antitone α ∧ Antitone β ∧
      D.IsHighestWeight μ (integralRows (s.basis (basis₀)) α β) := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩ := signature_row_bounds P hθ D hD C hpos hχ
  have hc (i : Fin a ⊕ Fin b) : (basis₀).repr χ i = (m i : ℂ) := by
    change (B₀).dualBasis.repr χ i = _
    rw [Basis.dualBasis_repr, hm]
  obtain ⟨α,hα,hx⟩ := RowSigns.integral (fun i ↦ m (.inl i)) hε (fun i ↦ hc (.inl i)) ha ha'
  obtain ⟨β,hβ,hy⟩ := RowSigns.integral (fun j ↦ m (.inr j)) hδ (fun j ↦ hc (.inr j)) hb hb'
  let s := PlaneSigns.along (basis₀) ε δ χ
  refine ⟨s,α,β,hα,hβ,?_⟩
  have e : χ = integralRows (s.basis (basis₀)) α β :=
    integralRows_of_coordinates _ (fun i ↦ (s.repr _ χ (.inl i)).trans (hx i))
      (fun j ↦ (s.repr _ χ (.inr j)).trans (hy j))
  exact e ▸ hχ

include C in
theorem integral_rows (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (R : CompactTorusMap D (B₀) 1) (μ : CompactType A₀) :
    ∃ s : PlaneSigns a b ε δ, ∃ α β, Antitone α ∧ Antitone β ∧
      D.IsHighestWeight μ (integralRows (s.basis (basis₀)) α β) := by
  obtain ⟨χ,hχ⟩ := D.exists_highestWeight μ
  obtain ⟨m,hm⟩ := R.integral hχ
  exact integral_rows_of_weight P hθ D Q C hD hε hδ hpos hχ m
    (fun i ↦ by simpa only [one_mul] using hm i)

include C in
theorem genuine_rows (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    {X : HC.{0} ρP.pair} {μ : CompactType A₀}
    (R : SpinTorus D (B₀)) (hg : R.Genuine X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction) :
    ∃ s : PlaneSigns a b ε δ, ∃ α β, Antitone α ∧ Antitone β ∧
      D.IsHighestWeight μ (spinRows (s.basis (basis₀)) α β) := by
  obtain ⟨χ,hχ⟩ := D.exists_highestWeight μ
  obtain ⟨⟨α,ha⟩,⟨β,hb⟩⟩ := signed_genuine_rows P hθ D hD C hε hδ hpos R hg ho hχ
  exact ⟨PlaneSigns.along (basis₀) ε δ χ,α,β,ha.1,hb.1,(PlaneSigns.spin_eq (basis₀) ha hb) ▸ hχ⟩

end ClassicalFPP.SectionSix
