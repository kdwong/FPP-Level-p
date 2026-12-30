import ClassicalFPP.SectionEightWeights
import ClassicalFPP.SectionEightUnfolding
import ClassicalFPP.SectionSevenCompactNeighbor

/-! Exterior Pieri for both connected forms, including the half-integral lattice. -/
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
open RationalComodule SectionFour
namespace StarCoordinates
variable (C : StarCoordinates D n)
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hconn : ∀ x : ℂ ⊗[ℝ] A₀, x * x = x → x = 0 ∨ x = 1)

include hA hconn in
/-- A dominant exterior-square shift occurs in the full tensor product
of the original compact type with the complexified noncompact space. -/
theorem exterior_neighbor (μ : CompactType A₀) {m : Fin n → ℤ} (hm : Antitone m)
    (hμ : D.IsHighestWeight μ (C.weight m)) {i j : Fin n} (hij : i ≠ j)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hd : Antitone (exteriorShift m i j ε)) :
    ∃ τ, D.IsHighestWeight τ (C.weight (exteriorShift m i j ε)) ∧ D.IsNeighbor μ τ := by
  have hsign : (ε : ℂ) = 1 ∨ (ε : ℂ) = -1 := by rcases hε with rfl|rfl <;> simp
  let ν := C.weight (exteriorShift m i j ε) - C.weight m
  have hwt : ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ T : D.h, ⁅((T : P.k) : 𝔤),u⁆ = ν T • u := by
    obtain ⟨u,hp,hn,he⟩ := C.exterior_weight hij hsign
    refine ⟨u,hp,hn,fun T ↦ ?_⟩
    rw [he,show ν = _ from C.weight_change m hij ε]
    rfl
  have he : C.weight m + ν = C.weight (exteriorShift m i j ε) := by unfold ν; abel
  have h := compact_neighbor D hA hconn μ hμ hwt (by
    intro α ha
    refine ⟨by rw [he]; exact C.weight_dominant hd α ha,fun t x hp hx ht ↦ ?_⟩
    linarith [C.spectrum_bound α ha t x hp hx ht,C.weight_dominant hm α ha])
  rwa [he] at h

include hA hconn in
/-- On a nontrivial maximal residual interval there is a direction of
the required sign for which the raised or lowered pair occurs. -/
theorem residual_neighbor (μ : CompactType A₀) {m : Fin n → ℤ} {hm : Antitone m}
    {hp : ∀ i j, m i % 2 = m j % 2} (hμ : D.IsHighestWeight μ (C.weight m))
    {d : ℕ} {t : ℤ} (L : Longest (Sites.ofWeight m hm hp) d t) (hd : 2 ≤ d) :
    ∃ (ε : ℤ) (i j : Fin d) (τ : CompactType A₀), (ε = 1 ∨ ε = -1) ∧ ε*t ≤ 0 ∧ i ≠ j ∧
      D.IsHighestWeight τ (C.weight (exteriorShift m (L.index i) (L.index j) ε)) ∧
      D.IsNeighbor μ τ := by
  obtain ⟨ε,i,j,hε,ht,hij,h⟩ := L.dominant hd
  obtain ⟨τ,hτ,hn⟩ := C.exterior_neighbor hA hconn μ hm hμ (L.injective.ne hij) hε h
  exact ⟨ε,i,j,τ,hε,ht,hij,hτ,hn⟩

variable {p q : ℕ} (U : StarCoordinates D (p+q))

include hA hconn in
theorem folded_neighbor (μ : CompactType A₀) {m : Fin (p+q) → ℤ} (hm : Antitone m)
    (hμ : D.IsHighestWeight μ (U.weight m))
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) (hd : Antitone (change m ε i j)) :
    ∃ τ, D.IsHighestWeight τ (U.weight (change m ε i j)) ∧ D.IsNeighbor μ τ := by
  have hij : foldedTopIndex q i ≠ foldedBottomIndex p j := by
    intro he
    have he' := congrArg Fin.val he
    simp only [foldedTopIndex,foldedBottomIndex,Fin.val_castAdd,Fin.val_natAdd] at he'
    omega
  obtain ⟨s,hs,he⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ delta ε = 2 * s := by
    cases ε
    · exact ⟨1,.inl rfl,by norm_num [delta,show UnitaryDirection.minus ≠ UnitaryDirection.plus by decide]⟩
    exact ⟨-1,.inr rfl,by norm_num [delta,show UnitaryDirection.minus ≠ UnitaryDirection.plus by decide]⟩
  have hc : change m ε i j = exteriorShift m (foldedTopIndex q i) (foldedBottomIndex p j) s := by
    funext k
    rw [change,he,exteriorShift]
  rw [hc] at hd ⊢
  exact U.exterior_neighbor hA hconn μ hm hμ hij hs hd

end StarCoordinates
end ClassicalFPP.SectionEight
