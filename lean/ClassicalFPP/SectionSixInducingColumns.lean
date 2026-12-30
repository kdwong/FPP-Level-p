import ClassicalFPP.SectionSixHarmonicInclusion
import ClassicalFPP.SectionSixCompactAdjoint
import ClassicalFPP.SectionSixCompactReciprocity
import ClassicalFPP.SectionSixFamilyForms
import ClassicalFPP.PairRestrictedDualRestriction

/-! The harmonic inclusion for the inducing compact group. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "lev" => Representations.restrictCompactPoints N.parabolicData.compact

abbrev inducingPoints : WithConv (B →ₐ[ℂ] ℂ) →* (pt) :=
  Representations.restrictCompactPoints N.parabolicData.compact

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem inducingType_eq (U : CompactType A) :
    inducingType N U = (pointRepresentation U.action).comp (lev) := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro u
  exact LinearMap.tensorComponent_map k.ofConv.toLinearMap LinearMap.id
    (r₀).toCoalgHom.toLinearMap (U.action.coact u)

/-- Compact inclusion of the residual lowest type with the prescribed
actions of the inducing rotations and signs. The corresponding points
are self-adjoint for the compact real form. -/
structure InducingColumns (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
    (U : CompactType A) (ρ : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) R.SmallSpace)
    (hP : P.AdjointDefinedOverReal) where
  fibre : R.OrientedFibre (pointRepresentation (B := B) (V := Z.V) Z.coaction)
  sign : ℂ
  inclusion : HarmonicInclusion fibre
    (pointRepresentation (B := ℂ ⊗[ℝ] A) (V := Fin U.dim → ℂ) U.action) ρ
    (inducingPoints N) sign
  torus_real : ∀ i, (P.pairCoordinatesConjugation hP).coordinate.point
    (inducingPoints N (fibre.torus i)) =
    (inducingPoints N (fibre.torus i))⁻¹
  sign_real : ∀ s, (P.pairCoordinatesConjugation hP).coordinate.point
    (inducingPoints N (fibre.sign s)) =
    (inducingPoints N (fibre.sign s))⁻¹

variable {U : CompactType A} {ρ : Representation ℂ (WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) R.SmallSpace}
  {hP : P.AdjointDefinedOverReal}
  (D : InducingColumns N Z U ρ hP)

/-- The compact real action on the actual inclusion. -/
def InducingColumns.compactMap :
    (typeAt κ U).IntertwiningMap (R.columnRepresentation (ρ.comp κ) R.odd.card) :=
  ⟨D.inclusion.j.toLinearMap, fun k ↦ D.inclusion.j.2 (κ k)⟩

/-- The same vectors compute both compact restriction and the column
coefficients of adjoint evaluation. -/
theorem InducingColumns.coefficients
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hK : ∀ k, ∃ p : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A p) :
    ∃ (C : HarmonicColumns D.fibre (inducingType N U) (conj D.sign))
      (H : (Fin U.dim → ℂ) →ₗ⋆[ℂ] (Fin U.dim → ℂ) →ₗ[ℂ] ℂ),
      H.IsSymm ∧ (∀ v, v ≠ 0 → 0 < (H v v).re) ∧
      (∀ k x y, H (typeAt κ U k x) (typeAt κ U k y) = H x y) ∧
      ∀ u, InducingColumns.compactMap N Z κ D u = ∑ t, H (C.vector t) u • R.tableauBasis t := by
  rw [inducingType_eq]
  obtain ⟨H, hs, hi, hp⟩ := exists_positive_invariant_form_of_compactPoints κ hc U.action
  let γ := (P.pairCoordinatesConjugation hP).coordinate
  have ha (p : pt) (hr : γ.point p = p⁻¹) (x y) :
      H (pointRepresentation U.action p x) y = H x (pointRepresentation U.action p y) := by
    have h := compact_point_adjoint κ hsep γ (conjugation_fixes_points hP hK)
      U.action H hs hi p⁻¹ x y
    rwa [CoordinateConjugation.point_inv, hr, inv_inv] at h
  obtain ⟨C, hC⟩ := D.inclusion.harmonic_columns H hs hp
    (fun i ↦ ha _ (D.torus_real i)) (fun s ↦ ha _ (D.sign_real s))
  exact ⟨C, H, hs, hp, hi, hC⟩

end IntegralDatum
end ClassicalFPP.SectionSix
