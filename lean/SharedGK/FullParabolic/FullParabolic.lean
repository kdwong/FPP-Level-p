import SharedGK.Modules.Basic
import SharedGK.DerivedFunctors.RightDerived
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Degree-zero induction from the whole Lie algebra and the whole group. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.HarishChandraPair

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g] (H : HarishChandraPair K g)

def CompactMap.identity : H.CompactMap H where
  hom := MonoidHom.id K
  coordinate := BialgHom.id ℂ _
  pullback _ := by ext; rfl
  tangent := LieHom.id
  embedding := by ext; rfl
  differential _ := by ext; rfl
  adjoint _ := rfl

theorem fullStable : H.Stable ⊤ where
  contains _ := by trivial
  invariant _ _ _ := by trivial

/-- The Levi projection for the whole Lie algebra. -/
def fullProjection : (fullStable H).Projection (fullStable H) where
  le := le_rfl
  π := LieHom.id
  retraction _ := rfl
  equivariant _ _ := rfl

namespace FullParabolic

local notation "P" => fullProjection H
local notation "T" => fullStable H
local notation "R" => CompactMap.identity H

/-- The kernel of the Levi projection is zero. -/
theorem zeroRadical : Subsingleton (P).radical.V :=
  ⟨fun v w ↦ (P).radicalInclusion_injective
    (((P).radicalInclusion_mem v).trans ((P).radicalInclusion_mem w).symm)⟩

/-- The normalization uses the determinant of the zero space. -/
theorem determinant_eq_one : ClassicalFPP.GKCoordinates.determinantCoefficient (P).radical.coaction = 1 := by
  let : Subsingleton (P).radical.V := zeroRadical H
  let : IsEmpty (Fin (Module.finrank ℂ (P).radical.V)) := by
    rw [Module.finrank_zero_of_subsingleton]
    infer_instance
  exact Matrix.det_isEmpty

private theorem group (X : GK.{0} (T).pair) (k : K) (v : X.V) :
    ((P).normalizedInflation.obj X).compactAction k v = X.compactAction k v := by
  rw [Stable.Projection.normalizedInflation_compactAction, determinant_eq_one, map_one, one_smul]

private theorem lie (X : GK.{0} (T).pair) (Z : (⊤ : LieSubalgebra ℂ g)) (v : X.V) :
    ((P).normalizedInflation.obj X).lieAction Z v = X.lieAction Z v := by
  let := zeroRadical H
  rw [Stable.Projection.normalizedInflation_lieAction,
    show (P).radical.lieAction ((P).π Z) = 0 from Subsingleton.elim _ _,
    map_zero, zero_smul, add_zero]
  rfl

/-- Normalized inflation is the identity on vectors. -/
def inflationIso : (P).normalizedInflation ≅ 𝟭 (GK.{0} (T).pair) :=
  NatIso.ofComponents
    (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) (group H X) (lie H X))
    (fun _ ↦ GK.hom_ext rfl)

private def restrictionIso : (R).restrict ≅ 𝟭 (GK.{0} H) :=
  NatIso.ofComponents
    (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ ↦ GK.hom_ext rfl)

/-- In degree zero the right derived functor of restriction's right adjoint
is the identity when both compact groups coincide. -/
def zuckermanIso : (R).rightZuckerman 0 ≅ 𝟭 (GK.{0} H) := by
  letI := (R).zuckermanAdjunction.isRightAdjoint
  exact (R).zuckerman.rightDerivedZeroIsoSelf ≪≫
    (R).zuckermanAdjunction.rightAdjointUniq (Adjunction.id.ofNatIsoLeft (restrictionIso H).symm)

theorem full : (T).restrict.Full where
  map_surjective {X Y} f := by
    let a := GK.linear f
    have hk := GK.group f
    have hl := GK.lie f
    exact ⟨GK.ofLinear (X := X) (Y := Y) a hk
      (fun Z ↦ hl ⟨Z, by trivial⟩), GK.hom_ext rfl⟩

theorem faithful : (T).restrict.Faithful where
  map_injective {X Y} f g e := by
    have h := congrArg (fun q : (T).restrict.obj X ⟶ (T).restrict.obj Y ↦ GK.linear q) e
    exact GK.hom_ext h

/-- Coinduction from the entire Lie algebra inverts the change of coordinates. -/
def lieIso : (T).restrict ⋙ (T).coinduce ≅ 𝟭 (GK.{0} H) := by
  letI := full H
  letI := faithful H
  exact (asIso (T).coinductionAdjunction.unit).symm

/-- For the full parabolic the actual normalized functor in degree zero is
naturally isomorphic to the identity on the given algebraic category. -/
def inductionIso :
    (T).restrict ⋙ (R).rightCohomologicalInduction P 0 ≅ 𝟭 (GK.{0} H) := by
  let j : (P).normalizedCoinduction ≅ (T).coinduce :=
    Functor.isoWhiskerRight (inflationIso H) (T).coinduce ≪≫ Functor.leftUnitor _
  let e : (R).rightCohomologicalInduction P 0 ≅ (T).coinduce :=
    Functor.isoWhiskerLeft (P).normalizedCoinduction (zuckermanIso H) ≪≫
      Functor.rightUnitor _ ≪≫ j
  exact Functor.isoWhiskerLeft (T).restrict e ≪≫ lieIso H

end FullParabolic
end Langlands.RealCoveringGroups.HarishChandraPair
