import AlgebraicFPP.SphericalPolarStabilizer
import ClassicalFPP.RationalVectorStabilizerHopf
import ClassicalFPP.RationalStabilizerTangent
import SharedGK.ParabolicPairs.InductionPairs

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

variable {l : Type} [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

/-- A point of the compact group lifts to the scheme-theoretic stabilizer
precisely when its adjoint action fixes the given vector. -/
theorem adjoint_stabilizer_points (H : l) (k : R.K) :
    (∃ t : Points (rationalStabilizerCoordinate P.adjoint H),
      inducedCompactMap (rationalStabilizerRestriction P.adjoint H) R t = k) ↔
      R.pair.adjoint k H = H := by
  let r := rationalStabilizerRestriction P.adjoint H
  have hs : Function.Surjective r := rationalStabilizerRestriction_surjective _ _
  have he : R.pair.adjoint k H = atPoint (R.point k) P.adjoint H :=
    LinearMap.congr_fun (R.adjoint k).symm H
  rw [he, ← rationalStabilizerIdeal_le_ker_iff_atPoint,
    ← rationalStabilizerRestriction_kernel]
  constructor
  · rintro ⟨t, rfl⟩ x hx
    change r x = 0 at hx
    change R.point (inducedCompactMap r R t) x = 0
    rw [← inducedCompactMap_eval r R t.ofConv x, hx, map_zero]
  intro hk
  let f := r.toAlgHom.liftOfSurjective hs (R.point k) hk
  refine ⟨toConv f, R.pointsEquiv.injective ?_⟩
  change R.pointsEquiv (R.pointsEquiv.symm (pointPullback r (toConv f))) = R.pointsEquiv k
  rw [MulEquiv.apply_symm_apply]
  exact WithConv.ext (AlgHom.liftOfSurjective_comp _ hs _ hk)

variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- Every infinitesimal compact symmetry fixing the vector lifts to the Lie
algebra of its algebraic stabilizer, including when the compact group acts
through a covering homomorphism. -/
theorem adjoint_stabilizer_tangent (Q : CartanPair A g) (H : ℂ ⊗[ℝ] g)
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (hD : ⁅Q.inclusion D,H⁆ = 0) :
    ∃ E, coordinateTangentMap (rationalStabilizerRestriction Q.adjoint H) E = D := by
  exact exists_rationalStabilizer_tangent_lift (rationalStabilizerRestriction Q.adjoint H)
    (rationalStabilizerRestriction_surjective _ _) Q.adjoint.coact H
    (rationalStabilizerRestriction_kernel _ _) D ((Q.adjoint_differential D H).trans hD)

end ClassicalFPP.ABPTV
