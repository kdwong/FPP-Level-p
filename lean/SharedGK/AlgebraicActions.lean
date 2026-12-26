import ClassicalFPP.RationalFirstLevel
import SharedGK.Constituents

/-! The lowest compact type and the selected simple subquotient on joint actions. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.CompactType

universe u

variable {A₀ g : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates (ℂ ⊗[ℝ] A₀) g}
  (R : P.toGKCoordinates.Presentation) (δ : CompactType A₀)

theorem occurs_iff_containsType (Y : GKModule.{u} P) :
    δ.Occurs Y.coaction ↔ (Y.joint R).ContainsType (R.action δ.action) := by
  letI := Y.coaction
  letI := δ.action
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨R.homEquiv δ.action Y.coaction f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨(R.homEquiv δ.action Y.coaction).symm f, hf⟩

end ClassicalFPP.CompactType

namespace ClassicalFPP
universe u

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] {P : CartanPair A₀ g₀}
  (R : P.pairCoordinates.toGKCoordinates.Presentation)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

namespace HarishChandraAction

variable (Y : JointRepresentation.{u} R.K (ℂ ⊗[ℝ] g₀))
  (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)

/-- The given Lie action and the unique coaction of the given compact action. -/
def fromJoint : HarishChandraAction P Y.V where
  compactAction := (GKModule.ofJoint (P := P.pairCoordinates) R Y hY.1).coaction
  lieAction := Y.lieAction
  harishChandra := (GKModule.isHC_ofJoint (P := P.pairCoordinates) R Y hY.1).mpr hY

@[simp] theorem fromJoint_joint : (fromJoint R Y hY).toGKModule.joint R = Y :=
  GKModule.joint_ofJoint (P := P.pairCoordinates) R Y hY.1

theorem fromJoint_irreducible :
    (fromJoint R Y hY).IsIrreducible ↔ Y.JointlyIrreducible := by
  let X := (fromJoint R Y hY).toGKModule
  have he : X.joint R = Y := fromJoint_joint R Y hY
  exact (X.simple_iff R).trans (congrArg JointRepresentation.JointlyIrreducible he).to_iff

end HarishChandraAction

namespace CompactWeightData

variable (D : CompactWeightData P)

/-- Minimal cost among the highest weights of the occurring rational types. -/
def IsLowestJoint (Y : JointRepresentation.{u} R.K 𝔤) (δ : CompactType A₀) : Prop :=
  Y.ContainsType (R.action δ.action) ∧ ∃ μ, D.IsHighestWeight δ μ ∧
    ∀ (σ : CompactType A₀) ν, Y.ContainsType (R.action σ.action) →
      D.IsHighestWeight σ ν → D.cost μ ≤ D.cost ν

theorem lowest_joint_iff (X : GKModule.{u} P.pairCoordinates) (δ : CompactType A₀) :
    D.IsLowestJoint R (X.joint R) δ ↔ D.IsLowest X.coaction δ := by
  simp only [IsLowestJoint, IsLowest, ← CompactType.occurs_iff_containsType R]

theorem lowest_fromJoint (Y : JointRepresentation.{u} R.K 𝔤)
    (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction) (δ : CompactType A₀) :
    D.IsLowestJoint R Y δ ↔
      D.IsLowest (HarishChandraAction.fromJoint R Y hY).compactAction δ := by
  have h := D.lowest_joint_iff R (HarishChandraAction.fromJoint R Y hY).toGKModule δ
  rw [HarishChandraAction.fromJoint_joint] at h
  exact h

end CompactWeightData

namespace GKModule

variable (X M : GKModule.{u} P.pairCoordinates) (δ : CompactType A₀)

/-- The unique simple constituent containing the prescribed type, expressed
directly by the two actions of the algebraic Harish–Chandra pair. -/
theorem unique_joint_constituent
    (hu : ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
      GKModule.IsSubquotient Y M → δ.Occurs Y.coaction → Nonempty (X ≅ Y)) :
    ∀ Y : JointRepresentation.{u} R.K 𝔤, Y.JointlyIrreducible →
      Y.IsJointSubquotient (M.joint R) R.pair → Y.ContainsType (R.action δ.action) →
      (X.joint R).IsIsomorphic Y := by
  intro Y hs hq hδ
  let Z := ofJoint (P := P.pairCoordinates) R Y hq.1
  have e : Z.joint R = Y := joint_ofJoint R Y hq.1
  apply (joint_isomorphic_iff R X Y hq.1).mpr
  refine hu Z ((Z.simple_iff R).mpr ?_) ((joint_subquotient_iff R Z M).mp ?_)
    ((δ.occurs_iff_containsType R Z).mpr ?_)
  · change (Z.joint R).JointlyIrreducible
    exact e.symm ▸ hs
  · exact e.symm ▸ hq
  · exact e.symm ▸ hδ

end GKModule
end ClassicalFPP
