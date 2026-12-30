import ClassicalFPP.SectionFourTrivialEndLowestNormalization
import ClassicalFPP.SectionFourTrivialPlaneLowestNormalization
import ClassicalFPP.SectionFourTrivialPrescribedTwoLineInjectivity

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m R l b : ℕ}

local notation "rank" => r + 1
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "J" => Lemma47SplitBlock R l b
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "Cℂ" => ℂ ⊗[ℝ] C
local notation "P" => originalSymplecticCartanPair rank
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom C
local notation "ρ" c => ((pointRepresentation c).comp κ)
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin rank) ℝ
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R l b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => @lemma47SplitAxis rank (Fin m) J I e d
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card
local notation "sidx" j => (Option.some (α := Fin (N + 1)) j)
local notation "τweight" τ => originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))
local notation "SympConj" => originalSymplecticPairConjugation rank

section

variable
    (s : ComplementaryWallSequence
      (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u z : Fin (r + 1) ⊕ Fin (r + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) z →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) z)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d)))
    (i : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d)
      (S.map (plateauTrivialLineAxis e))).card) (t : Lemma47SplitBlock R l b → ℂ) (v : ℂ)

private abbrev adjacentRelativeModule (side : Bool) :
    Representations.{0} (lemma47SplitLeviPair (s.descendingWall i)) :=
  prescribedWallRelativeStandardModule (n := rank) (m := m) (R := R) (j := l) (b := b)
    e d hd he S s href Z i side t v

local notation:max "V" side:arg => adjacentRelativeModule e d hd he S s href Z i t v side
local notation:max "Matches" α:arg => (∀ u z : Fin rank ⊕ Fin rank,
  (w (s.descendingFlag i.castSucc) u < w (s.descendingFlag i.castSucc) z ∧
    w (s.descendingWall i) u = w (s.descendingWall i) z) ↔
  (α : ComplementaryRootSignature J).Crosses (prescribedWallLabel e u) (prescribedWallLabel e z))

set_option maxHeartbeats 1400000 in
/-- The lowest compact normalizations of the relative operator at the
three possible kinds of complementary wall. -/
structure PrescribedAdjacentLowestNormalization
    (k : Fin R → ℕ)
    (T : @Quiver.Hom (Representations.{0} (lemma47SplitLeviPair (s.descendingWall i)))
      inferInstance (V false) (V true)) : Prop where
  endWall : ∀ p ∈ S, Matches (ComplementaryRootSignature.end (.inr (.inr p) : J)) →
    PrescribedEndLowestNormalization (n := r) (m := m) (R := R) (j := l) (b := b)
      e d hd he S s href i t v p Z (m + 1) T
  planeWall : ∀ p ∈ S, ∀ (q : Fin R) (sgn : Bool), Matches (prescribedPlaneLineRoot q p sgn) →
    PrescribedPlaneLowestNormalization (n := r) (m := m) (R := R) (j := l) (b := b)
      e d hd he S s href i t v q p sgn Z (k q) T
  twoLineWall : ∀ p ∈ S, ∀ (q : Fin l ⊕ Fin b) (sgn : Bool), (.inr p : Fin l ⊕ Fin b) ≠ q →
    Matches (if sgn then ComplementaryRootSignature.sumFixed (.inr (.inr p) : J) (.inr q)
      else ComplementaryRootSignature.difference (.inr (.inr p) : J) (.inr q)) →
    PrescribedTwoLineLowestNormalization (n := r) (m := m) (R := R) (j := l) (b := b)
      e d hd he S s href i t v Z T p q sgn

end

end ClassicalFPP.SectionFour
