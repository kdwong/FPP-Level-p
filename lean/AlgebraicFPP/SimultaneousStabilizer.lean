import ClassicalFPP.RationalFamilyStabilizer
import AlgebraicFPP.SphericalStabilizerIntegral
import AlgebraicFPP.SphericalPolarStabilizer
import SharedGK.Modules.Structure

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule CompactHecke

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℂ B]
local notation "C" => ℂ ⊗[ℝ] A

open Langlands.LinearAlgebraicGroups Langlands.HarishChandra
open SectionNine.CompactInduction

variable {l ι : Type} [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
  [Fintype ι] [DecidableEq ι]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
  (H : ι → l)

/-- The image on complex points is the common centralizer of the tuple. -/
theorem simultaneous_points (k : R.K) :
    (∃ t : Points (familyStabilizer P.adjoint H),
      inducedCompactMap (familyRestriction P.adjoint H) R t = k) ↔
      ∀ j, R.pair.adjoint k (H j) = H j := by
  have he : atPoint (R.point k) P.adjoint = R.pair.adjoint k := R.adjoint k
  rw [← he, ← familyRestriction_points]
  let r := familyRestriction P.adjoint H
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t.ofConv, AlgHom.ext fun f ↦ ?_⟩
    exact (inducedCompactMap_eval r R t.ofConv f).trans
      (congrArg (fun x ↦ R.point x f) ht)
  rintro ⟨q, hq⟩
  refine ⟨toConv q, R.pointsEquiv.injective ?_⟩
  change R.pointsEquiv (R.pointsEquiv.symm (pointPullback r (toConv q))) = R.pointsEquiv k
  rw [MulEquiv.apply_symm_apply]
  exact WithConv.ext hq

include R in
/-- A compact Lie algebra element centralizing every entry lifts to the
Lie algebra of the common algebraic stabilizer. -/
theorem simultaneous_tangent (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (hD : ∀ j, ⁅P.inclusion D, H j⁆ = 0) :
    ∃ E, coordinateTangentMap (familyRestriction P.adjoint H) E = D :=
  familyRestriction_tangent P.adjoint H D (fun j ↦ (R.adjoint_differential D (H j)).trans (hD j))

variable (Γ : PairConjugation P)

/-- Conjugation preserves the defining ideal of the common centralizer
of a family of real vectors. This argument uses complex points and
therefore applies unchanged to a reductive Lie algebra with center. -/
theorem simultaneous_ideal (hB : AlgebraicPointsSeparate (familyStabilizer P.adjoint H))
    (hH : ∀ j, Γ.lie (H j) = H j) :
    ∀ x, familyRestriction P.adjoint H x = 0 →
      familyRestriction P.adjoint H (Γ.coordinate.equiv x) = 0 := by
  let r := familyRestriction P.adjoint H
  intro x hx
  apply hB
  intro q
  let p := toConv (q.comp r.toAlgHom)
  have hf : ∀ j, atPoint p.ofConv P.adjoint (H j) = H j :=
    (familyRestriction_points P.adjoint H p.ofConv).mp ⟨q,rfl⟩
  have hc : ∀ j, atPoint (Γ.coordinate.point p).ofConv P.adjoint (H j) = H j := by
    intro j
    have he := Γ.adjoint p (H j)
    rw [hf j, hH j] at he
    exact he.symm
  have hz := (familyRestriction_ker P.adjoint H (Γ.coordinate.point p).ofConv).mpr hc
    (show x ∈ RingHom.ker r.toAlgHom.toRingHom from hx)
  change conj (q (r (Γ.coordinate.equiv x))) = 0 at hz
  rw [map_zero]
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hz

namespace CompactRealization
variable (K : CompactRealization A) [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

include K in
/-- Normalized integration on the pointwise stabilizer of a finite family
of real elements in the compact group. -/
theorem simultaneous_integral (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (hH : ∀ j, Γ.lie (H j) = H j) :
    let U := familyStabilizer P.adjoint H
    ∃ Λ : Module.Dual ℂ U, Λ 1 = 1 ∧ IsLeftIntegral (toConv Λ) ∧
      ∀ t : Points U, ∀ b, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ U U) b) = Λ b := by
  have hs := familyRestriction_surjective P.adjoint H
  have hd := quotient_points _ hs
  have hk := simultaneous_ideal H Γ hd hH
  rw [hΓ] at hk
  exact K.subgroup_integral _ hs hk

end CompactRealization
end ClassicalFPP.ABPTV
