import ClassicalFPP.SectionEightIntervalParabolic
import AlgebraicFPP.CompatibleCartan

/-! The bottom-layer Cartan attached to a proper residual interval. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n d : ℕ} {t : ℤ} {C : StarCoordinates D n} {S : Sites (Fin n)}
  (T : DiagonalChamber C S.shifted) (hD : D.HasKillingNorm)
  (L : Longest S d t) (hd : d < n)

local notation "Qᵢ" => T.parabolic hD L hd

def compatible : D.CompatibleChambers (Qᵢ) where
  contains H := (T.embed H).property
  positive := T.positive
  compact := T.compact
  regular α _ := T.regular α
  full α _ := T.cartan.rootBase_isPos_iff α

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)

def bottom : BottomLayerCartan D (Qᵢ) :=
  (T.compatible hD L hd).bottom hD hK hP

local notation "Uᵢ" => T.bottom hD L hd hK hP

theorem compact_grading :
    (Uᵢ).compactGrading = C.diagonalElement (S.grading d) := by
  apply T.embed.injective
  have h := (Uᵢ).grading_eq
  exact h

theorem compact_grading_apply (i : Fin n) :
    (C.coords (Uᵢ).compactGrading i).re =
      if i ∈ Set.range L.index then 0 else S.signedContent i := by
  rw [T.compact_grading,← C.basis_apply,C.diagonalElement_apply,Complex.ofReal_re]
  exact L.grading_apply i

theorem positive_on_shifted (α : (Qᵢ).C.h.root) (ha : (Qᵢ).C.rootBase.IsPos α) :
    0 ≤ ((Uᵢ).root α (C.diagonalElement S.shifted)).re :=
  T.element_adapted α ha

end ClassicalFPP.SectionEight.DiagonalChamber
