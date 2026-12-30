import ClassicalFPP.SectionEightRealSupport
import ClassicalFPP.SectionEightIntervalParabolic
import ClassicalFPP.SectionEightRetainedEmbedding
import AlgebraicFPP.OrthogonalCutSummands

/-! The grading decomposition of the retained interval. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice

namespace StarCoordinates

variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]

/-- A paired union of eigenspaces of the diagonal grading gives
a real decomposition of the Levi. -/
def gradedCut (Q : ProperThetaStableParabolic P F)
    (hn : 2 ≤ n) (s : Set (J)) (hs : ∀ i, opposite i ∈ s ↔ i ∈ s)
    (d : J → ℂ) (hd : (C.phi Q.grading.val).val = diagonal d)
    (he : ∀ i j, d i = d j → (i ∈ s ↔ j ∈ s)) :
    OrthogonalCut Q C.phi s where
  involutive := opposite_twice
  card := by simp only [Fintype.card_sum,Fintype.card_fin]; omega
  opposite := hs
  color := side
  theta := C.theta
  eigenvalue := d
  diagonal := hd
  separate := he
  real_left := C.real_support hD hs
  real_right := C.real_support hD (fun i ↦ not_congr (hs i))

end StarCoordinates

variable {d : ℕ} {m : Fin n → ℤ} {hm : Antitone m}
  {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
local notation "S" => Sites.ofWeight m hm hp
variable (L : Longest (Sites.ofWeight m hm hp) d t)

local notation "s₀" => Set.range (Retains.doubleIndex (Longest.toRetains L))
local notation "u" => (fun i ↦ ((Sites.grading (S) d i : ℝ) : ℂ))

theorem Longest.in_retained (i : J) : i ∈ (s₀) ↔ diagonalEntries (u) i = 0 := by
  have h (j : Fin n) : (u) j = 0 ↔ j ∈ Set.range L.index := by
    rw [Complex.ofReal_eq_zero]
    exact L.contracted_iff j
  rcases i with j|j
  · change Sum.inl j ∈ (s₀) ↔ (u) j = 0
    rw [h]
    constructor
    · rintro ⟨a|a,ha⟩
      · exact ⟨a,Sum.inl.inj ha⟩
      cases ha
    rintro ⟨a,rfl⟩
    exact ⟨.inl a,rfl⟩
  change Sum.inr j ∈ (s₀) ↔ -(u) j = 0
  rw [neg_eq_zero,h]
  constructor
  · rintro ⟨a|a,ha⟩
    · cases ha
    exact ⟨a,Sum.inr.inj ha⟩
  rintro ⟨a,rfl⟩
  exact ⟨.inr a,rfl⟩

variable {C} (T : DiagonalChamber C (Sites.ofWeight m hm hp).shifted)

/-- For a proper interval the zero eigenspace is precisely the doubled
set of retained indices. -/
def DiagonalChamber.residualCut (hn : 2 ≤ d) (hd : d < n) :
    OrthogonalCut (T.parabolic hD L hd) C.phi (s₀) :=
  C.gradedCut hD _ (by omega) (s₀)
    (fun i ↦ by rw [L.in_retained,L.in_retained,entries_opposite,neg_eq_zero])
    (diagonalEntries (u)) (by
      change (C.phi (C.diagonalElement ((S).grading d)).val.val).val = _
      rw [C.diag,StarCoordinates.diagonalElement,C.coords.apply_symm_apply])
    (fun i j e ↦ by rw [L.in_retained,L.in_retained,e])

end ClassicalFPP.SectionEight
