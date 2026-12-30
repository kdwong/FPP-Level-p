import AlgebraicFPP.UnitaryFullLowest
import AlgebraicFPP.UnitaryJointOrientations

/-! The number of lowest weights of the full block induction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The lowest compact types of the full induction are indexed by
the two independent choices of orientations, on and off the walls. -/
def fullLowestEquiv (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z) :
    ((d.Wall → Bool) × (d.PositiveParallelogram → Bool)) ≃
      {μ : UnitaryWeight p q // F.IsLowestOnModule (Q.induceBlock Z) μ} := by
  let f (z : (d.Wall → Bool) × (d.PositiveParallelogram → Bool)) :
      {μ : UnitaryWeight p q // F.IsLowestOnModule (Q.induceBlock Z) μ} :=
    ⟨(d.orient (d.jointOrientation z.1 z.2)).lowestWeight,
      (Q.full_lowest_iff hc hd hZ _).mpr ⟨d.jointOrientation z.1 z.2,rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ he ↦ d.joint_lowest_injective hd
    (congrArg Subtype.val he),?_⟩
  rintro ⟨μ,hμ⟩
  obtain ⟨s,rfl⟩ := (Q.full_lowest_iff hc hd hZ μ).mp hμ
  exact ⟨(d.atWalls s,fun k ↦ s k.val),
    Subtype.ext (congrArg UnitaryBlockDatum.lowestWeight (d.orient_joint hd s))⟩

theorem card_full_lowest (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z) :
    Nat.card {μ : UnitaryWeight p q // F.IsLowestOnModule (Q.induceBlock Z) μ} =
      2 ^ (Fintype.card d.Wall + Fintype.card d.PositiveParallelogram) := by
  rw [Nat.card_congr (Q.fullLowestEquiv hc hd hZ).symm,Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,pow_add]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
