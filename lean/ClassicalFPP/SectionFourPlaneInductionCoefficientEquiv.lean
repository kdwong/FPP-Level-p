import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.CompactInductionCoefficientEquiv
import ClassicalFPP.SectionFourPlaneDiscreteSeriesGroupIdentification
import ClassicalFPP.SectionFourPlaneSignedFibre

/-!
# Independence of the plane-and-line compact realization from a plane model

An equivalence of the original orthogonal-plane representations remains an
equivalence after the determinant-sign twist and after compact induction.
The resulting map acts pointwise on induced sections.
-/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open ClassicalFPP.CompactSections
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.style.haveILetI false

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [AddCommGroup E] [Module ℂ E]

/-- An equivalence of plane representations remains an equivalence after
twisting both representations by the same determinant-sign character. -/
def planeSignedFibreEquiv
    {ρ : Representation ℂ planeOriginalPlaneCompact D}
    {τ : Representation ℂ planeOriginalPlaneCompact E}
    (a : Representation.Equiv ρ τ) (m : ℕ) :
    Representation.Equiv (planeSignedFibreRepresentation ρ m)
      (planeSignedFibreRepresentation τ m) :=
  Representation.Equiv.mk a.toLinearEquiv (by
    intro g
    apply LinearMap.ext
    intro v
    change a (((planePlaneDetSign ^ m) g : ℂ) • ρ g v) =
      ((planePlaneDetSign ^ m) g : ℂ) • τ g (a v)
    rw [map_smul]
    exact congrArg (fun w : E ↦ ((planePlaneDetSign ^ m) g : ℂ) • w)
      (a.toIntertwiningMap.isIntertwining ρ τ g v))

/-- An equivalence of plane representations remains an equivalence on the
original compact realization of the plane-and-line induction. -/
def planeOriginalInductionCoefficientEquiv
    {ρ : Representation ℂ planeOriginalPlaneCompact D}
    {τ : Representation ℂ planeOriginalPlaneCompact E}
    (a : Representation.Equiv ρ τ) (m : ℕ) :
    Representation.Equiv
      (planeOriginalCompactInduction (planeSignedFibreRepresentation ρ m)).toRepresentation
      (planeOriginalCompactInduction (planeSignedFibreRepresentation τ m)).toRepresentation := by
  let b := planeSignedFibreEquiv a m
  let c : Representation.Equiv
      ((planeSignedFibreRepresentation ρ m).comp planeOriginalCompactPlaneProjection)
      ((planeSignedFibreRepresentation τ m).comp planeOriginalCompactPlaneProjection) :=
    Representation.Equiv.mk b.toLinearEquiv (by
      intro g
      exact b.isIntertwining' (planeOriginalCompactPlaneProjection g))
  let i : planeOriginalCompactIntersection →* planeOriginalCompactSubgroup :=
    Subgroup.inclusion (show planeOriginalCompactIntersection ≤
      planeOriginalCompactSubgroup from inf_le_right)
  exact compactInducedCoefficientEquiv
    (I := 𝓘(ℝ, planeCompactRealModel)) i c

/-- The equivalence on induced sections applies the original plane
equivalence to the value at every compact point. -/
theorem planeOriginalInductionCoefficientEquiv_apply
    {ρ : Representation ℂ planeOriginalPlaneCompact D}
    {τ : Representation ℂ planeOriginalPlaneCompact E}
    (a : Representation.Equiv ρ τ) (m : ℕ)
    (f : planeOriginalCompactInducedSpace (planeSignedFibreRepresentation ρ m))
    (k : planeOriginalCompactSubgroup) :
    ((planeOriginalInductionCoefficientEquiv a m) f).val.val k =
      a (f.val.val k) := rfl

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

/-- An arbitrary irreducible original plane discrete series with the stated
lowest circle weight has the same signed plane-and-line compact realization
as the explicit two-string representation. -/
theorem nonempty_planeOriginalInductionEquiv_of_lowest_circle
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    [IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (k : ℕ) (hk : 2 ≤ k)
    (hlow : HasLowestPlaneCircleWeight (D := D) k)
    (m : ℕ) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    Nonempty (Representation.Equiv
      (planeOriginalCompactInduction
        (planeSignedFibreRepresentation
          (planeDiscreteCompactAction k (by omega : 0 < k)) m)).toRepresentation
      (planeOriginalCompactInduction (planeSignedFibreRepresentation ρ m)).toRepresentation) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  obtain ⟨e, he⟩ := exists_planeDiscreteGroupLieEquiv_of_lowest_circle ρ h k hk hlow
  let a : Representation.Equiv (planeDiscreteCompactAction k (by omega : 0 < k)) ρ :=
    Representation.Equiv.mk e.toLinearEquiv (by
      intro g
      apply LinearMap.ext
      intro v
      exact he g v)
  exact ⟨planeOriginalInductionCoefficientEquiv a m⟩

end ClassicalFPP.SectionFour.RealPlane
