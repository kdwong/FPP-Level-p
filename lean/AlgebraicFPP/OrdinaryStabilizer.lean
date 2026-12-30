import AlgebraicFPP.SphericalStabilizer
import ClassicalFPP.OrdinaryCompactPair

/-! The compact subgroup of an ordinary Levi, including all its components. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "O" => compactPair P (u)
open SectionNine.CompactInduction WithConv

theorem stabilizer_fixes : (O).adjoint.coact H = H ⊗ₜ[ℂ] (1 : B) :=
  rationalStabilizerRestriction_fixes P.adjoint H

theorem stabilizer_tangent (Y : P.k) (hy : ⁅H,Y.val⁆ = 0) :
    Y.val ∈ (O).inclusion.range := by
  have hY : Y.val ∈ P.inclusion.range := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact Y.property
  obtain ⟨D,hd⟩ := hY
  change P.inclusion D = Y.val at hd
  obtain ⟨E,hE⟩ := adjoint_stabilizer_tangent P H D (by rw [hd,← lie_skew,hy,neg_zero])
  refine ⟨E,?_⟩
  change P.inclusion (coordinateTangentMap (u) E) = Y.val
  rw [hE,hd]

theorem stabilizer_point (p : (B) →ₐ[ℂ] ℂ) :
    atPoint (p.comp (u).toAlgHom) P.adjoint H = H := by
  apply (rationalStabilizerIdeal_le_ker_iff_atPoint P.adjoint H _).mp
  rw [← rationalStabilizerRestriction_kernel]
  intro x hx
  change (u) x = 0 at hx
  change p ((u) x) = 0
  rw [hx,map_zero]

theorem stabilizer_action (R : P.pairCoordinates.Presentation) (t : Points (B)) :
    R.pair.adjoint (inducedCompactMap (u) R t) H = H :=
  (adjoint_stabilizer_points R H _).mp ⟨t,rfl⟩


variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

theorem stabilizer_separates : AlgebraicPointsSeparate (B) :=
  CompactRealization.quotient_points (u) (rationalStabilizerRestriction_surjective _ _)


variable (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)

include K hP hr in
/-- The algebraic stabilizer of a real element has a compact real form. -/
theorem stabilizer_reductive : IsLinearlyReductive.{0} (B) := by
  obtain ⟨S,rfl⟩ := exists_real_lie_element H hr
  let r := rationalStabilizerRestriction P.adjoint ((1:ℂ) ⊗ₜ[ℝ] S)
  have hs : Function.Surjective r := rationalStabilizerRestriction_surjective _ _
  have hc := CompactMultiplicity.real_stabilizer_kernel hP S r
    (rationalStabilizerRestriction_kernel _ _)
  let γ := CoordinateConjugation.complexification A
  exact K.subgroup_reductive (CompactRealization.quotient_points r hs) (γ.quotient r hs hc)
    r hs (γ.quotient_apply r hs hc)

@[instance_reducible] def stabilizerPresentation : (O).Presentation :=
  compactPresentation P (u) (rationalStabilizerRestriction_surjective _ _)
    (stabilizer_reductive P H K hP hr)

end ClassicalFPP.OrdinaryGrading
