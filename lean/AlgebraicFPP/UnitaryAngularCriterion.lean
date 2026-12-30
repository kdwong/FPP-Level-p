import AlgebraicFPP.UnitaryAngularMutual
import AlgebraicFPP.UnitarySingularObstruction
import AlgebraicFPP.CyclicEigenSubquotient

/-! The reversal criterion in the simple inducing subquotient. -/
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

/-- In a simple subquotient of the Levi principal series, a change
of orientation at a parallelogram forces strict positivity of every
paired exponent in that block. No restriction is placed on the other
orientations. -/
theorem angular_positive_of_two (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hne : b k ≠ b' k) (hb : (d.orient b').IsValid) (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} Q.leviPair} (hx : X.IsIrreducible)
    (hX : Representations.IsSubquotient X Z)
    (hl : (Q.withOrientations b).HasAngularLine 0 X.action)
    (hl' : (Q.withOrientations b').HasAngularLine 0 X.action) :
    ∀ i, 0 < (d.block k).exponent i := by
  obtain ⟨v,hv,h₁⟩ := (Q.angular_vector_iff b X.action).mp hl
  obtain ⟨w,hw,h₂⟩ := (Q.angular_vector_iff b' X.action).mp hl'
  let U := Q.leviPairPresentation
  letI := U.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap U.injective
  let χ (t : Fin d.length → Bool) (x : Q.levi) :=
    (d.orient t).angularTrace 0 (C.lie x.val)
  obtain ⟨a,c,_,ha,hc,hc',he⟩ := hX.cyclic_eigen_lifts Q.connected U.linearReductivity hx
    (χ := χ b) (ψ := χ b') hv h₁ hw h₂
  by_contra hn
  exact Q.angular_singular_obstruction k hd hk hne hb hn hZ ha hc' hc he

/-- The exact reversal criterion for the two angular lines of
a single parallelogram in the inducing Levi. -/
theorem angular_reversal_iff (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hne : b k ≠ b' k) (he : ∀ l, l ≠ k → b l = b' l)
    (hb : (d.orient b).IsValid) (hb' : (d.orient b').IsValid) (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} Q.leviPair} (hx : X.IsIrreducible)
    (hX : Representations.IsSubquotient X Z)
    (hl : (Q.withOrientations b).HasAngularLine 0 X.action) :
    (Q.withOrientations b').HasAngularLine 0 X.action ↔
      ∀ i, 0 < (d.block k).exponent i :=
  ⟨Q.angular_positive_of_two k hd hk hne hb' hZ hx hX hl,
    fun h ↦ Q.angular_reversal_positive k hd hk hne he hb h hZ hX hl⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
