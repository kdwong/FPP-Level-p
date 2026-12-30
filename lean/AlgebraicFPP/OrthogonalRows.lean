import SharedGK.Modules.Basic
import AlgebraicFPP.CompactTorusLowest
import ClassicalFPP.SectionSevenGenuineRows

/-! Highest weights for the integral orthogonal lattice on the
actual Cartan. The terminal entry is left free in even dimension
until its orientation is chosen. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 490000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

/-- On an oriented integral row all coordinates are nonnegative
and weakly decreasing. This includes empty rows. -/
theorem integral_row {n ε : ℕ} (x : Fin n → ℂ) (m : Fin n → ℤ)
    (he : ε ≤ 1) (hm : ∀ i, x i = (m i : ℂ))
    (hd : ∀ i j : Fin n, i < j → |(x j).re| ≤ (x i).re)
    (ho : ε = 1 → ∀ i, 0 ≤ (x i).re) (hor : Oriented ε x) :
    ∃ α : Weight n, Antitone α ∧ ∀ i, x i = (α i : ℂ) := by
  have hn (i : Fin n) : 0 ≤ (x i).re := by
    by_cases h : ε = 1
    · exact ho h i
    by_cases hlast : i.val + 1 = n
    · exact hor (by omega) i hlast
    let j : Fin n := ⟨i.val + 1, by omega⟩
    exact (abs_nonneg _).trans (hd i j (by simp [j,Fin.lt_def]))
  have hu (i) : 0 ≤ m i := by
    have h := hn i
    rw [hm] at h
    simpa using h
  have hx (i) : x i = ((m i).toNat : ℂ) := by
    rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg (hu i)]
  refine ⟨fun i ↦ (m i).toNat, ?_, hx⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|hlt
  · exact le_rfl
  have h := (le_abs_self _).trans (hd i j hlt)
  rw [hx,hx] at h
  simpa using h

theorem integralRows_of_coordinates {a b : ℕ}
    {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} {D : CompactWeightData P}
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) {χ : Dual ℂ D.h}
    {α : Weight a} {β : Weight b}
    (hx : ∀ i, e.repr χ (.inl i) = (α i : ℂ)) (hy : ∀ j, e.repr χ (.inr j) = (β j : ℂ)) :
    χ = integralRows e α β := by
  apply e.repr.injective
  ext i
  rcases i with i|j
  · rw [hx]
    simp [integralRows,signedRows,realCoordinateWeightMap_coefficients]
  rw [hy]
  simp [integralRows,signedRows,realCoordinateWeightMap_coefficients]

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B V : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

include C in
theorem oriented_integral_rows (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (R : CompactTorusMap D (B₀) 1) {μ : CompactType A₀}
    (hor : OrientedHighest (basis₀) ε δ μ) :
    ∃ α β, Antitone α ∧ Antitone β ∧ D.IsHighestWeight μ (integralRows (basis₀) α β) := by
  obtain ⟨χ,hχ,h₁,h₂⟩ := hor
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩ := signature_row_bounds P hθ D hD C hpos hχ
  obtain ⟨m,hm⟩ := R.integral hχ
  have hc (i : Fin a ⊕ Fin b) : (basis₀).repr χ i = (m i : ℂ) := by
    change (B₀).dualBasis.repr χ i = _
    rw [Basis.dualBasis_repr, ← hm, one_mul]
  obtain ⟨α,hα,hx⟩ := integral_row _ (fun i ↦ m (.inl i)) hε (fun i ↦ hc (.inl i)) ha ha' h₁
  obtain ⟨β,hβ,hy⟩ := integral_row _ (fun j ↦ m (.inr j)) hδ (fun j ↦ hc (.inr j)) hb hb' h₂
  refine ⟨α,β,hα,hβ,?_⟩
  rw [← integralRows_of_coordinates (basis₀) (χ := χ) hx hy]
  exact hχ

end ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionSeven

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} {D : CompactWeightData P}

/-- Odd-dimensional factors and empty rows require no choice of orientation. -/
theorem oriented_of_odd_or_empty {a b ε δ : ℕ}
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) (μ : CompactType A)
    (ha : ε = 1 ∨ a = 0) (hb : δ = 1 ∨ b = 0) : OrientedHighest e ε δ μ := by
  obtain ⟨χ,hχ⟩ := D.exists_highestWeight μ
  refine ⟨χ,hχ,?_,?_⟩
  · intro h i hi
    omega
  intro h j hj
  omega

end ClassicalFPP.SectionSeven
