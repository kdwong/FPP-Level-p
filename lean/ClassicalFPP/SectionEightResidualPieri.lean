import ClassicalFPP.SectionEightPieri
import ClassicalFPP.SectionEightRealWeights

/-! The residual direction in both lattices and its actual ambient compact type. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n

variable {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d : ℕ} {t ε : ℤ}

/-- The change of the two outermost or the two innermost entries
of the retained interval, in doubled coordinates. -/
def newRow (S : Sites (Fin n)) (m : Fin n → ℤ) (d : ℕ) (t ε : ℤ) (k : Fin n) : ℤ :=
  m k + increment S d t ε k

structure Permitted (S : Sites (Fin n)) (d : ℕ) (t ε : ℤ) : Prop where
  sign : ε = 1 ∨ ε = -1
  toward : ε*t ≤ 0
  boundary (i) : S.val i ≠ ε * (2 * (d : ℤ) + 2) + t

theorem Permitted.end_value {S : Sites (Fin n)} (h : Permitted S d t ε) :
    (ε : ℝ) * ((t : ℝ)/2) = -|(t : ℝ)/2| := by
  have ht : (ε : ℝ)*t ≤ 0 := by exact_mod_cast h.toward
  rcases h.sign with rfl|rfl
  · norm_num at ht ⊢
    rw [abs_of_nonpos (by linarith [show (t : ℝ) ≤ 0 by exact_mod_cast ht] : (t : ℝ)/2 ≤ 0)] <;> ring
  norm_num at ht ⊢
  rw [abs_of_nonneg (by linarith [show 0 ≤ (t : ℝ) by exact_mod_cast ht] : 0 ≤ (t : ℝ)/2)] <;> ring

open RationalComodule
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
local notation "S" => Sites.ofWeight m hm hp
local notation "w" => newRow (S) m d t ε

include hA hconn in
theorem permitted_neighbor {μ : CompactType A₀}
    (hμ : D.IsHighestWeight μ (C.weight m)) (R : Retains (S) d t)
    (hd : 2 ≤ d) (h : Permitted (S) d t ε) :
    (∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B'] {Q' : ProperThetaStableParabolic P B'}
      (T' : BottomLayerCartan D Q'), T'.compactDominant (C.weight (w))) ∧
      ∃ τ, D.IsHighestWeight τ (C.weight (w)) ∧ D.IsNeighbor μ τ := by
  obtain ⟨i,j,hij,he⟩ := edge_iff_pair R hd h.sign
  have hne := R.injective.ne hij
  let _ : Nontrivial (Fin n) := ⟨_,_,hne⟩
  have hw : Antitone (w) := edge_dominant hm hp h.sign h.boundary
  refine ⟨fun {_} _ _ {_} T' ↦ C.compact_dominant T' hw,?_⟩
  have eq : (w) = exteriorShift m (R.index i) (R.index j) ε := by
    funext k
    simp only [newRow,increment,exteriorShift,he]
  rw [eq] at hw ⊢
  exact C.exterior_neighbor hA hconn μ hm hμ hne h.sign hw

end StarCoordinates
end ClassicalFPP.SectionEight
