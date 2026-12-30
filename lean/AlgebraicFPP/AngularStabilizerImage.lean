import AlgebraicFPP.RegularSplitStabilizer
import AlgebraicFPP.AngularCoefficient
import AlgebraicFPP.AngularSigns

/-! The image of the compact stabilizer depends only on the regular Cartan. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open OrdinaryInduction.Angular RationalComodule TauCeti.Comodule ABPTV InnerConjugacy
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
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "O" => compactPair P (u)
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

variable [P.pairCoordinates.Presentation] (K : CompactRealization A) [PreconnectedSpace K.K]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)
local notation "M" => splitLevi P H

include K hc in
theorem stabilizer_lift_of_regular (Y : C.h) (k : (B) →ₐ[ℂ] ℂ) :
    ∃ l : rationalStabilizerCoordinate P.adjoint Y.val →ₐ[ℂ] ℂ,
      k.comp (u).toAlgHom = l.comp (rationalStabilizerRestriction P.adjoint Y.val).toAlgHom := by
  let r := k.comp (u).toAlgHom
  let e := atPointLieEquiv r P.adjoint P.preservesBracket
  have he : e H = H := (atPointLieEquiv_apply _ _ _ _).trans (stabilizer_point P H k)
  have hreg : H ∈ regularSet C.h := hc ▸ positive_regular C
  have hY : e Y.val = Y.val := centralizer_pointwise C e (compact_fixesCenter P K r)
    hc he Y.val ((regular_centralizer C.h hreg _).mp Y.property)
  let q := rationalStabilizerRestriction P.adjoint Y.val
  have hs : Function.Surjective q := rationalStabilizerRestriction_surjective _ _
  have hk : RingHom.ker q.toAlgHom.toRingHom ≤ RingHom.ker r.toRingHom := by
    unfold q
    rw [rationalStabilizerRestriction_kernel, rationalStabilizerIdeal_le_ker_iff_atPoint]
    exact (atPointLieEquiv_apply _ _ _ _).symm.trans hY
  exact ⟨q.toAlgHom.liftOfSurjective hs r hk,(AlgHom.liftOfSurjective_comp _ hs _ hk).symm⟩

include K hc in
/-- The two compact stabilizers have the same image on algebraic points. -/
theorem stabilizer_same_image (U : C.h) (hu : ∀ j : C.h.root, (j.val U).re ≠ 0) :
    SameImage (u).toAlgHom (rationalStabilizerRestriction P.adjoint U.val).toAlgHom := by
  subst H
  refine ⟨stabilizer_lift_of_regular P _ K C rfl U, ?_⟩
  intro l
  obtain ⟨k,hk⟩ := stabilizer_lift_of_regular P U.val K (reorient C U hu) rfl C.positiveElement l
  exact ⟨k,hk.symm⟩

end ClassicalFPP.OrdinaryGrading
