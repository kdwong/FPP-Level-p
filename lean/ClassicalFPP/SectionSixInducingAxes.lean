import ClassicalFPP.SectionSixInitialType
import ClassicalFPP.SectionSixSpecialAction
import ClassicalFPP.SectionSixSignedCopy
import ClassicalFPP.SectionSixInducingColumns

/-! Lemma 6.3. The signed compact realization from the inducing rotations and reflections. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module SectionFive
set_option quotPrecheck false
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))


namespace IntegralDatum
variable {R : IntegralDatum} {u s ε δ : ℕ}
  {hP : P.AdjointDefinedOverReal}
  {ρ : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) R.SmallSpace}
  {α : Representation ℂ K R.LargeSpace} {D : CompactWeightData P}
  {e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h)} {lam : Weight s}
local notation "pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

/-- The compact actions of the inducing subgroup in the defining
representation. There is no choice of harmonic inclusion or Hodge sign. -/
structure InducingAxes (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
    (ρ : Representation ℂ (pts) R.SmallSpace) (hP : P.AdjointDefinedOverReal) where
  fibre : R.OrientedFibre (pointRepresentation (B := B) (V := Z.V) Z.coaction)
  planes : ∀ i a, ρ (inducingPoints N (fibre.torus i)) (Pi.basisFun ℂ _ a) =
    rotationScalar (R.plusAxis i) (R.minusAxis i) a • Pi.basisFun ℂ _ a
  lines : ∀ s a, ρ (inducingPoints N (fibre.sign s)) (Pi.basisFun ℂ _ a) =
    signScalar s a • Pi.basisFun ℂ _ a
  torus_real : ∀ i, (P.pairCoordinatesConjugation hP).coordinate.point
    (inducingPoints N (fibre.torus i)) =
    (inducingPoints N (fibre.torus i))⁻¹
  sign_real : ∀ s, (P.pairCoordinatesConjugation hP).coordinate.point
    (inducingPoints N (fibre.sign s)) =
    (inducingPoints N (fibre.sign s))⁻¹

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [PreconnectedSpace K]

/-- The prescribed lowest weight is realized inside the columns.
At middle height the intertwining map is chosen in a Hodge eigenspace. -/
theorem InducingAxes.lowest (Y : InducingAxes N Z ρ hP)
    (X₂ : RationalAction κ (ρ.comp κ))
    (hr : ρ = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action)
    (hβ : ∀ k x y, R.smallForm (ρ (κ k) x) (ρ (κ k) y) = R.smallForm x y)
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (ord : RowOrder D.positiveElement (fun i ↦ e (.inr i)))
    (small : SmallRowAxes e α X₂ δ)
    (hf : 0 < R.f) (shape : R.HasShape lam u ε δ) :
    ∃ U : CompactType A, D.IsHighestWeight U (integralRows e 0 lam) ∧
      Nonempty (InducingColumns N Z U ρ hP) := by
  have hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A) := fun x y h ↦ hs x y fun _ ↦ h _
  obtain ⟨U, hU, ho⟩ := small.original_type (smallOrthogonal hβ) hr hs hc ord hf shape
  let _ : Nontrivial (Fin U.dim → ℂ) := U.simple.1
  let _ : IsIrreducible (pointRepresentation U.action) :=
    pointRepresentation_irreducible hA U.action U.simple.2
  have he (k) : ρ (κ k) =
      pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action (κ k) := X₂.atPoint k
  have hq (k) (x y : R.SmallSpace) :
      R.smallForm (ρ k x) (ρ k y) = R.smallForm x y := by
    rw [hr]
    exact small_form_at_points κ hs X₂.action (by intro q; rw [← he]; exact hβ q) k x y
  have hd (k) : (ρ k).det = 1 := by
    rw [hr]
    exact small_det_at_points κ hs X₂.action (by intro q; rw [← he]; exact hβ q) hc k
  obtain ⟨z, ⟨j⟩⟩ := signed_copy (F := Y.fibre) (φ := inducingPoints N) (ρ := ρ)
    (δ := pointRepresentation (B := ℂ ⊗[ℝ] A) (V := Fin U.dim → ℂ) U.action)
    hq hd ho Y.planes Y.lines
  exact ⟨U, hU, ⟨⟨Y.fibre, z, j, Y.torus_real, Y.sign_real⟩⟩⟩

end IntegralDatum
end ClassicalFPP.SectionSix
