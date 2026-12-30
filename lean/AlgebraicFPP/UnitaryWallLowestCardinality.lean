import AlgebraicFPP.UnitaryPacketLowestTypes
import AlgebraicFPP.UnitaryJointOrientations

/-! Uniform number of lowest compact types across the singular packet. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations UnitarySection

/-- Fix the orientation at every singular parallelogram. All choices
of the remaining orientations are realized in that one simple module. -/
def wallLowestEquiv (std : C.IsStandard) (hd : d.IsValid) (t : d.Wall → Bool) :
    (d.PositiveParallelogram → Bool) ≃
      {μ : UnitaryWeight p q // F.IsLowestOnModule (F.wallModule d t) μ} := by
  let f (u : d.PositiveParallelogram → Bool) :
      {μ : UnitaryWeight p q // F.IsLowestOnModule (F.wallModule d t) μ} :=
    ⟨(d.orient (d.jointOrientation t u)).lowestWeight,
      (wall_lowest_iff std hd t _).mpr
        ⟨d.jointOrientation t u,rfl,funext fun k ↦ (d.joint_wall t u k).symm⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v he
    have h : (t,u) = (t,v) := d.joint_lowest_injective hd (congrArg Subtype.val he)
    exact congrArg Prod.snd h
  rintro ⟨μ,hμ⟩
  obtain ⟨s,rfl,hs⟩ := (wall_lowest_iff std hd t μ).mp hμ
  subst t
  exact ⟨fun k ↦ s k.val,
    Subtype.ext (congrArg UnitaryBlockDatum.lowestWeight (d.orient_joint hd s))⟩

/-- Every simple subquotient attaining the minimum has exactly the
same number of lowest types. -/
theorem PacketMember.card_lowest (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) :
    Nat.card {μ : UnitaryWeight p q // F.IsLowestOnModule X μ} =
      2 ^ Fintype.card d.PositiveParallelogram := by
  obtain ⟨t,⟨e⟩⟩ := hX.iso_wallModule std hd
  let a : {μ : UnitaryWeight p q // F.IsLowestOnModule X μ} ≃
      {μ : UnitaryWeight p q // F.IsLowestOnModule (F.wallModule d t) μ} :=
    Equiv.subtypeEquivRight (fun μ ↦ F.isLowestOnModule_pairIso_iff e μ)
  rw [Nat.card_congr a,Nat.card_congr (wallLowestEquiv std hd t).symm,
    Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]

end UnitaryMatrixCoordinates

end ClassicalFPP
