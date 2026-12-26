import SharedGK.AlgebraicActions
import SharedGK.Points
import ClassicalFPP.ComplexPointHom
import ClassicalFPP.ExternalHermitianCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HermitianHarishChandraModules

/-! Invariant Hermitian forms on joint representations and their coordinate presentations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GKCoordinates.Presentation

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} (R : P.Presentation)

/-- The prescribed complex group is the group of points of the chosen coordinates. -/
def pointsEquiv : R.K ≃* WithConv (A →ₐ[ℂ] ℂ) :=
  MulEquiv.ofBijective ((pointPullback R.coord.toBialgHom).comp (ABPTV.points R.pair.group)) (by
    constructor
    · intro k l h
      have he : R.point k = R.point l := congrArg WithConv.ofConv h
      apply R.pair.group.point.injective
      apply AlgHom.ext
      intro y
      obtain ⟨x, rfl⟩ := R.coord.surjective y
      exact DFunLike.congr_fun he x
    · intro p
      obtain ⟨k, e⟩ := R.point_surjective p.ofConv
      exact ⟨k, WithConv.ext e⟩)

end GKCoordinates.Presentation

universe u

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] {P : CartanPair A₀ g₀}
  (R : P.pairCoordinates.toGKCoordinates.Presentation)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "C" => WithConv (A₀ →ₐ[ℝ] ℝ)

namespace ABPTV

/-- The compact real points in the specified complex algebraic group. -/
def realInclusion : C →* R.K :=
  R.pointsEquiv.symm.toMonoidHom.comp (RationalComodule.complexPointHom A₀)

theorem point_realInclusion (k : C) :
    R.point (realInclusion R k) = complexPoint A₀ k.ofConv :=
  congrArg WithConv.ofConv (R.pointsEquiv.apply_symm_apply
    (RationalComodule.complexPointHom A₀ k))

end ABPTV

namespace HarishChandraAction

variable (Y : JointRepresentation.{u} R.K (ℂ ⊗[ℝ] g₀))
  (hY : IsHarishChandraModule R.pair Y.compactAction Y.lieAction)

/-- The actions of real points on the original vector space agree exactly. -/
theorem fromJoint_actAtRealPoint (k : C) (v : Y.V) :
    (fromJoint (P := P) R Y hY).actAtRealPoint k.ofConv v =
      Y.compactAction (ABPTV.realInclusion (P := P) R k) v := by
  have he : R.action (fromJoint (P := P) R Y hY).compactAction = Y.compactAction :=
    (R.exists_coaction hY.1.1).choose_spec
  exact (show (fromJoint (P := P) R Y hY).actAtRealPoint k.ofConv v =
      R.action (fromJoint (P := P) R Y hY).compactAction (ABPTV.realInclusion (P := P) R k) v by
    rw [R.action_apply, ABPTV.point_realInclusion]
    rfl).trans (congrArg (fun ρ : Representation ℂ R.K Y.V ↦ ρ (ABPTV.realInclusion (P := P) R k) v) he)

variable [Module ℝ Y.V] [IsScalarTower ℝ ℂ Y.V]

/-- No scalar change of the Hermitian form occurs in passing to the joint action. -/
def invariantFormEquiv :
    (fromJoint (P := P) R Y hY).InvariantHermitianForm ≃
      {b : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ //
        IsInvariantHermitianForm (Y.compactAction.comp (ABPTV.realInclusion (P := P) R))
          (realLieAction Y.lieAction) b} := by
  refine Equiv.subtypeEquivRight fun b ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h k v w
    change b (Y.compactAction (ABPTV.realInclusion (P := P) R k) v)
      (Y.compactAction (ABPTV.realInclusion (P := P) R k) w) = _
    rw [← fromJoint_actAtRealPoint R Y hY, ← fromJoint_actAtRealPoint R Y hY]
    exact h k.ofConv v w
  · intro h k v w
    have e := fromJoint_actAtRealPoint R Y hY (toConv k)
    exact (congrArg₂ (fun x y : Y.V ↦ b x y) (e v) (e w)).trans (h (toConv k) v w)

theorem fromJoint_hermitian [IsKilling ℂ 𝔤] :
    (fromJoint (P := P) R Y hY).IsHermitian ↔
      ∃ b : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ,
        IsHermitianHarishChandraModule R.pair (ABPTV.realInclusion (P := P) R)
          Y.compactAction Y.lieAction b := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H.toForm, hY, (invariantFormEquiv R Y hY H).property, hH⟩
  · rintro ⟨b, _, hb, hn⟩
    exact ⟨(invariantFormEquiv R Y hY).symm ⟨b, hb⟩, hn⟩

theorem fromJoint_unitarizable :
    (fromJoint (P := P) R Y hY).IsUnitarizable ↔
      IsUnitarizableHarishChandraModule R.pair (ABPTV.realInclusion (P := P) R)
        Y.compactAction Y.lieAction := by
  rw [isUnitarizableHarishChandraModule_iff]
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H.toForm, ⟨hY, (invariantFormEquiv R Y hY H).property,
      nondegenerate_of_re_pos _ hH⟩, hH⟩
  · rintro ⟨b, ⟨_, hb, _⟩, hp⟩
    exact ⟨(invariantFormEquiv R Y hY).symm ⟨b, hb⟩, hp⟩

end HarishChandraAction
end ClassicalFPP
