import SharedGK.Hermitian
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.SeparatingPointRestriction

/-! The group and coordinate isotypic subspaces agree inside the original representation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

namespace GKCoordinates.Presentation

variable {A g T V : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]
  {P : GKCoordinates A g} (R : P.Presentation)

theorem action_eq_points (c : TauCeti.Comodule ℂ A V) :
    R.action c = (pointRepresentation c).comp R.pointsEquiv.toMonoidHom := by
  apply MonoidHom.ext
  intro k
  exact LinearMap.ext (R.action_apply c k)

/-- Evaluation at the group elements preserves the entire isotypic space. -/
theorem isotypic_eq (c : TauCeti.Comodule ℂ A T) (d : TauCeti.Comodule ℂ A V) :
    letI := c
    letI := d
    isotypic (R.action c) (R.action d) =
      ⨆ f : TauCeti.Comodule.Hom ℂ A T V, LinearMap.range f.toLinearMap := by
  letI := c
  letI := d
  have h : SeparatingPointFamily fun k ↦ (R.pointsEquiv k).ofConv := by
    intro a b he
    apply R.separates a b
    intro p
    obtain ⟨k, rfl⟩ := R.point_surjective p
    exact he k
  rw [action_eq_points, action_eq_points,
    restriction_isotypic R.pointsEquiv.toMonoidHom h, range_evaluation]

end GKCoordinates.Presentation

universe u

namespace LeviCompactType

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates B g} (L : P.toGKCoordinates.Presentation)
  (τ : LeviCompactType B) (Z : GKModule.{u} P)

theorem joint_isotypic :
    ClassicalFPP.isotypic (L.action τ.action) (Z.joint L).compactAction =
      τ.isotypic Z.coaction := L.isotypic_eq τ.action Z.coaction

theorem occurs_iff_containsType :
    τ.Occurs Z.coaction ↔ (Z.joint L).ContainsType (L.action τ.action) := by
  letI := τ.action
  letI := Z.coaction
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨L.homEquiv τ.action Z.coaction f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨(L.homEquiv τ.action Z.coaction).symm f, hf⟩

end LeviCompactType

namespace CompactType

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] {P : CartanPair A₀ g₀}
  (R : P.pairCoordinates.toGKCoordinates.Presentation)
  (δ : CompactType A₀) (Y : JointRepresentation.{u} R.K (ℂ ⊗[ℝ] g₀))
  (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)

theorem joint_isotypic :
    ClassicalFPP.isotypic (R.action δ.action) Y.compactAction =
      δ.isotypic (HarishChandraAction.fromJoint R Y hY).compactAction := by
  have he : R.action (HarishChandraAction.fromJoint R Y hY).compactAction =
      Y.compactAction := (R.exists_coaction hY.1.1).choose_spec
  exact (congrArg (ClassicalFPP.isotypic (R.action δ.action)) he.symm).trans
    (R.isotypic_eq δ.action _)

theorem occurs_fromJoint :
    δ.Occurs (HarishChandraAction.fromJoint R Y hY).compactAction ↔
      Y.ContainsType (R.action δ.action) := by
  have h := δ.occurs_iff_containsType R (HarishChandraAction.fromJoint R Y hY).toGKModule
  rw [HarishChandraAction.fromJoint_joint] at h
  exact h

end CompactType
end ClassicalFPP
