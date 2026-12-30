import AlgebraicFPP.UnitaryAngularCriterion
import AlgebraicFPP.UnitaryOrientationInduction
import AlgebraicFPP.Symplectic.UnitaryTemperedPacket

/-! The angular characters of a simple Levi subquotient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant

variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {b b' : Fin d.length → Bool} {Z : Representations.{0} Q.leviPair}

/-- Two choices that agree at each parallelogram with a zero
exponent give angular lines in precisely the same subquotients. -/
theorem angular_of_agreement (hd : d.IsValid) (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} Q.leviPair} (hX : Representations.IsSubquotient X Z)
    (hl : (Q.withOrientations b).HasAngularLine 0 X.action)
    (ha : ∀ k : d.Wall, b k.val = b' k.val) :
    (Q.withOrientations b').HasAngularLine 0 X.action := by
  apply d.orient_induction (s := b)
    (fun t ↦ (Q.withOrientations t).HasAngularLine 0 X.action) hl
  intro j hne a c hn he h
  by_cases hk : (d.block j).IsParallelogram
  · apply Q.angular_reversal_positive j hd hk hn he (d.orient_valid hd a) _ hZ hX h
    intro i
    exact lt_of_le_of_ne ((hd.1 j).2.2.2 i) fun e ↦ hne (ha ⟨j,hk,i,e.symm⟩)
  obtain ⟨v,hv,hv'⟩ := (Q.angular_vector_iff a X.action).mp h
  apply (Q.angular_vector_iff c X.action).mpr
  refine ⟨v,hv,fun x hx ↦ ?_⟩
  rw [hv' x hx,d.orient_eq_of_not_parallelogram j hk he]

/-- In a simple inducing subquotient the full list of angular
orientations is determined by its values on the zero walls. -/
theorem angular_orientation_iff (hd : d.IsValid) (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} Q.leviPair} (hx : X.IsIrreducible)
    (hX : Representations.IsSubquotient X Z)
    (hl : (Q.withOrientations b).HasAngularLine 0 X.action) :
    (Q.withOrientations b').HasAngularLine 0 X.action ↔
      ∀ k : d.Wall, b k.val = b' k.val := by
  refine ⟨fun ht j ↦ ?_,Q.angular_of_agreement hd hZ hX hl⟩
  obtain ⟨i,hi⟩ := j.property.2
  by_contra hn
  exact (Q.angular_positive_of_two j.val hd j.property.1 hn
    (d.orient_valid hd b') hZ hx hX hl ht i).ne' hi

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
