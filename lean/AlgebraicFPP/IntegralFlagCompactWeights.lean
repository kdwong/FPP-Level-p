import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagRealRows
import AlgebraicFPP.IntegralFlagPlacement
import AlgebraicFPP.IntegralFlagReindex

/-! The compact weights of the two oriented real axes. -/

set_option Elab.async false


noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}


open VectorIndex

variable {D : CompactWeightData P} {s δ : ℕ} {e : Fin s → Dual ℂ D.h}
  {ρ : Representation ℂ K V}


open OrdinaryGrading.RowRotation CompactFactor Langlands.LinearAlgebraicGroups

theorem realRow_of_placement (s₀ : RowSigns s δ)
    (u : Basis (VectorIndex s δ) ℂ V) (Z : RationalAction κ ρ)
    {Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A) → Matrix (VectorIndex s δ) (VectorIndex s δ) ℂ}
    (h : MatrixOn Z.action u Y)
    (w : D.h → Fin s → ℂ)
    (hw : ∀ i t, e i t = s₀.unit i • w t i)
    (hy : ∀ (t : D.h) i j,
        Y (P.compactTangentEquiv t.val) i j =
        realRowMatrix (Fin δ) (w t) (s₀.placement i) (s₀.placement j)) :
    RealRow P (D := D) e Z u := by
  intro t
  apply eigenBasis_diagonal
  · intro i
    rw [hw]
    exact h.single_column (t := P.compactTangentEquiv t.val) (j := .inl i)
      (fun j ↦ (hy t _ _).trans (s₀.entry_left _ i j))
  · intro i
    rw [hw]
    exact h.single_column (t := P.compactTangentEquiv t.val) (j := .inr (.inl i))
      (fun j ↦ (hy t _ _).trans (s₀.entry_right _ i j))
  intro z
  exact h.zero_column (t := P.compactTangentEquiv t.val) (j := .inr (.inr z))
    (fun j ↦ (hy t _ _).trans (s₀.entry_last _ z j))

#print axioms realRow_of_placement
end ClassicalFPP.SectionSix
