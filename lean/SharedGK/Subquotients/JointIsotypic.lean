import SharedGK.Modules.Basic
import AlgebraicFPP.Coordinates
import SharedGK.HermitianForms.Hermitian
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.SeparatingPointRestriction

/-! The group and coordinate isotypic subspaces agree inside the original representation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra ClassicalFPP.RationalComodule WithConv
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
  {P : GKCoordinates B g} [L : P.Presentation]
  (τ : LeviCompactType B) (Z : Representations.{u} P)

theorem joint_isotypic :
    ClassicalFPP.isotypic (L.action τ.action) Z.compactAction =
      τ.isotypic Z.coaction  := by
  rw [← Z.action_coaction]
  exact L.isotypic_eq τ.action Z.coaction

theorem occurs_iff_containsType :
    τ.Occurs Z.coaction ↔ Z.toJointRepresentation.ContainsType (L.action τ.action) := by
  letI := τ.action
  letI := Z.coaction
  change _ ↔ ∃ f : (L.action τ.action).IntertwiningMap Z.compactAction, f.toLinearMap ≠ 0
  rw [← Z.action_coaction]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨L.homEquiv τ.action Z.coaction f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨(L.homEquiv τ.action Z.coaction).symm f, hf⟩

end LeviCompactType

namespace CompactType

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] {P : CartanPair A₀ g₀}
  [R : P.pairCoordinates.Presentation]
  (δ : CompactType A₀) (X : HC.{u} R.pair)

theorem joint_isotypic :
    ClassicalFPP.isotypic (R.action δ.action) X.obj.compactAction =
      δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) R X).coaction :=
  ABPTV.inCoordinates_isotypic (S := P.pairCoordinates) R X δ

theorem occurs_on_hc :
    δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) R X).coaction ↔
      X.obj.toJointRepresentation.ContainsType (R.action δ.action) :=
  δ.occurs_iff_containsType (ABPTV.inCoordinates (P := P.pairCoordinates) R X)

end CompactType
end ClassicalFPP
