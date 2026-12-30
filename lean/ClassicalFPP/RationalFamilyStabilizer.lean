import ClassicalFPP.RationalFamilyVector
import ClassicalFPP.RationalVectorStabilizerHopf
import ClassicalFPP.RationalStabilizerTangent

noncomputable section
open scoped TensorProduct
open TauCeti.Comodule WithConv
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.RationalComodule

variable {B V ι : Type} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
  (c : TauCeti.Comodule ℂ B V) (v : ι → V)

open Langlands.RealCoveringGroups
variable [FiniteDimensional ℂ V]

/-- The coordinate algebra of the pointwise stabilizer of a finite family. -/
abbrev familyStabilizer :=
  rationalStabilizerCoordinate (familyCoaction c ι) (familyTensor v)

/-- Restriction of regular functions to the common stabilizer. -/
def familyRestriction : B →ₐc[ℂ] familyStabilizer c v :=
  rationalStabilizerRestriction (familyCoaction c ι) (familyTensor v)

theorem familyRestriction_surjective : Function.Surjective (familyRestriction c v) :=
  rationalStabilizerRestriction_surjective _ _

theorem familyRestriction_ker (p : B →ₐ[ℂ] ℂ) :
    RingHom.ker (familyRestriction c v).toAlgHom.toRingHom ≤ RingHom.ker p.toRingHom ↔
      ∀ j, atPoint p c (v j) = v j := by
  unfold familyRestriction
  rw [rationalStabilizerRestriction_kernel, rationalStabilizerIdeal_le_ker_iff_atPoint,
    fixed_familyTensor_iff]

theorem familyRestriction_points (p : B →ₐ[ℂ] ℂ) :
    (∃ q : familyStabilizer c v →ₐ[ℂ] ℂ, q.comp (familyRestriction c v).toAlgHom = p) ↔
      ∀ j, atPoint p c (v j) = v j := by
  rw [← familyRestriction_ker]
  constructor
  · rintro ⟨q,rfl⟩ x hx
    change familyRestriction c v x = 0 at hx
    change q (familyRestriction c v x) = 0
    rw [hx, map_zero]
  intro h
  have hs := familyRestriction_surjective c v
  exact ⟨(familyRestriction c v).toAlgHom.liftOfSurjective hs p h,
    AlgHom.liftOfSurjective_comp _ hs _ h⟩

/-- An infinitesimal symmetry of every member of the family lifts to the
Lie algebra of its pointwise stabilizer. -/
theorem familyRestriction_tangent (D : AlgebraicGroupLieAlgebra ℂ B)
    (h : ∀ j, LinearMap.tensorComponent (tangentFunctional B D) (c.coact (v j)) = 0) :
    ∃ E, coordinateTangentMap (familyRestriction c v) E = D :=
  exists_rationalStabilizer_tangent_lift (familyRestriction c v)
    (familyRestriction_surjective c v) (familyCoaction c ι).coact (familyTensor v)
    (rationalStabilizerRestriction_kernel _ _) D (differential_familyTensor c v D h)

end ClassicalFPP.RationalComodule
