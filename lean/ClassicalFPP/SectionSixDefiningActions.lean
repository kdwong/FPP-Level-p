import ClassicalFPP.SectionSixInducingColumns
import ClassicalFPP.SectionSixGeneratedProjection
import ClassicalFPP.SectionSixAxisForms
import ClassicalFPP.SectionSixSplitAxes

/-! Projection of the defining rectangle onto the new harmonic column. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module SectionFive
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)} {z : ℂ}
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
local notation "pt" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)


variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a) (E : R.SplitCoordinates a)
  {U : CompactType A} {hP : P.AdjointDefinedOverReal}
local notation "AdK" => ((pointRepresentation P.adjoint).comp κ : Representation ℂ K 𝔤)

/-- The two defining actions, with the noncompact rectangle of the
adjoint representation and its values on the real split lines. -/
structure DefiningActions
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (s : Fin R.f → ℂ ⊗[ℝ] g₀) (P : CartanPair A g₀) [P.pairCoordinates.Presentation] where
  large : Representation ℂ K R.LargeSpace
  small : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) R.SmallSpace
  orthogonal : ∀ k x y, R.smallForm (small (κ k) x) (small (κ k) y) = R.smallForm x y
  rectangle : Representation.IntertwiningMap ((pointRepresentation P.adjoint).comp κ)
    (large.tprod (small.comp κ))
  lines : ∀ i, rectangle (s i) = Pi.basisFun ℂ R.LargeAxis (.inl (R.realAxis i)) ⊗ₜ[ℂ]
    Pi.basisFun ℂ R.Axis (R.realAxis i)

namespace DefiningActions
variable {κ} {s : Fin R.f → ℂ ⊗[ℝ] g₀} (G : DefiningActions (R := R) κ s P)

/-- The restriction of the noncompact tensor to the two strings
of real axes, written as a matrix. -/
def realBlock : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ] Fin R.f → Fin R.f → ℂ :=
  let b : R.SmallSpace →ₗ[ℂ] Fin R.f → ℂ := LinearMap.pi fun i ↦
    LinearMap.proj (R.realAxis i)
  LinearMap.pi fun j ↦ (TensorProduct.lift
    ((LinearMap.proj (.inl (R.realAxis j)) : R.LargeSpace →ₗ[ℂ] ℂ).smulRight b)).comp
      G.rectangle.toLinearMap

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem entries (i j : Fin R.f) :
    G.realBlock (s i) j = if i = j then Pi.basisFun ℂ _ i else 0 := by
  ext k
  simp only [realBlock, LinearMap.pi_apply, LinearMap.comp_apply,
    IntertwiningMap.toLinearMap_apply, G.lines, TensorProduct.lift.tmul,
    LinearMap.smulRight_apply, LinearMap.proj_apply]
  by_cases he : i = j
  · subst j
    simp [Pi.basisFun_apply, Pi.single_apply, realAxis]
  simp [Pi.basisFun_apply, realAxis, he, Ne.symm he]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
include G in
theorem vector_ne_zero (i : Fin R.f) : s i ≠ 0 := by
  intro hz
  have h : G.realBlock (s i) i = Pi.basisFun ℂ _ i :=
    (G.entries i i).trans (if_pos rfl)
  rw [hz, map_zero] at h
  simpa using congrFun h i

end DefiningActions

namespace Column
variable {N S E} {D : SplitAxes N S E} (T : R.Column I)

def target {s : Fin R.f → ℂ ⊗[ℝ] g₀} (G : DefiningActions (R := R) κ s P) :=
  T.targetSpan G.large (G.small.comp κ) (R.furtherAction (G.small.comp κ)) R.furtherPlanes

/-- Construction of both the compact restriction and the harmonic
projection from a single inclusion of the lowest type. -/
theorem compact_columns (G : DefiningActions (R := R) κ D.vector P)
    (C : InducingColumns N Z U G.small hP)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hK : ∀ k, ∃ p : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A p) :
    ∃ (Y : HarmonicColumns C.fibre (inducingType N U) (conj C.sign))
      (H : (Fin U.dim → ℂ) →ₗ⋆[ℂ] (Fin U.dim → ℂ) →ₗ[ℂ] ℂ),
      H.IsSymm ∧ (∀ v, v ≠ 0 → 0 < (H v v).re) ∧
      (∀ k x y, H (typeAt κ U k x) (typeAt κ U k y) = H x y) ∧
      Nonempty (T.HarmonicProjection (V := ↥(T.target κ G).toSubmodule) (AdK) (typeAt κ U) (T.target κ G).toRepresentation
        D.vector G.realBlock Y.vector H) := by
  obtain ⟨Y, H, hs, hp, hi, hb⟩ := InducingColumns.coefficients N Z κ C hsep hc hK
  let _ : IsSemisimpleRepresentation (Representation.tprod (AdK) (typeAt κ U)) :=
    tensor_semisimple_of_compact_points κ hc P.adjoint U.action
  refine ⟨Y, H, hs, hp, hi, ?_⟩
  have hh := T.projection_to_span (K := K) (G := ℂ ⊗[ℝ] g₀) (U := Fin U.dim → ℂ)
    (A := R.LargeSpace) (W := R.FurtherSpace) (π := AdK) (δ := typeAt κ U)
    (α := G.large) (ρ := G.small.comp κ) (ω := R.furtherAction (G.small.comp κ))
    (s := D.vector) (r := G.realBlock) (y := Y.vector) (H := H)
    R.smallForm G.orthogonal R.smallForm_real R.largeLines R.largeLines_injective
    R.furtherPlanes R.furtherPlanes_ne_zero G.rectangle
    (fun i ↦ (G.lines i).trans (congrArg (fun v : R.LargeSpace ↦
      v ⊗ₜ[ℂ] Pi.basisFun ℂ R.Axis (R.realAxis i)) (R.largeLines_basis i).symm)) G.entries
    (InducingColumns.compactMap N Z κ C) R.tableauBasis hb R.tableauBasis_planes
  exact hh

end Column
end IntegralDatum
end ClassicalFPP.SectionSix
