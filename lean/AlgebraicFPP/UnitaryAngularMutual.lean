import AlgebraicFPP.UnitaryAngularTransition
import AlgebraicFPP.CyclicLineTransfer
import SharedGK.RationalRepresentations.Reductivity

/-! Mutual generation and reversal for a parallelogram with positive split exponents. -/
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

/-- When no split exponent of the parallelogram vanishes, each
determinant line generates the other inside the full series. -/
theorem angular_mutual (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hne : b k ≠ b' k) (he : ∀ l, l ≠ k → b l = b' l) (hb : (d.orient b).IsValid)
    (hx : ∀ i, 0 < (d.block k).exponent i) (hZ : Q.IsPrincipalSeries Z)
    (v : Z.V) (hn : v ≠ 0) (hv : Q.AngularVector b Z.action v) :
    ∃ w : Z.V, Q.AngularVector b' Z.action w ∧ Z.InCyclic v w ∧ Z.InCyclic w v := by
  obtain ⟨f,hf,_,hg⟩ := Q.principal_angular_evaluation Z hZ
  have hp : (∏ i, ((d.block k).exponent i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hx i).ne'
  obtain ⟨w,hw,hw',ht⟩ := Q.angular_transition k hd hk hne he hv f hf
  obtain ⟨u,hu,hu',ht'⟩ := Q.angular_transition k hd hk (Ne.symm hne)
    (fun l hl ↦ (he l hl).symm) hw f hf
  have h₀ : f u ≠ 0 := by rw [hu',hw']; exact mul_ne_zero hp (mul_ne_zero hp (hg b hb v hn hv))
  obtain ⟨a,ha⟩ := Q.angular_proportional hb hZ hn hv hu
  have ha' : a ≠ 0 := fun e ↦ h₀ (by rw [ha,e,zero_smul,map_zero])
  refine ⟨w,hw,ht,?_⟩
  intro U hU hw₀
  have hu₀ := U.smul_mem a⁻¹ (ht' U hU hw₀)
  rwa [ha,inv_smul_smul₀ ha'] at hu₀

/-- Positive-exponent reversal on every subquotient, before
cohomological induction. -/
theorem angular_reversal_positive (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hne : b k ≠ b' k) (he : ∀ l, l ≠ k → b l = b' l) (hb : (d.orient b).IsValid)
    (hx : ∀ i, 0 < (d.block k).exponent i) (hZ : Q.IsPrincipalSeries Z)
    {X : Representations.{0} Q.leviPair} (hX : Representations.IsSubquotient X Z)
    (hl : (Q.withOrientations b).HasAngularLine 0 X.action) :
    (Q.withOrientations b').HasAngularLine 0 X.action := by
  rw [Q.angular_vector_iff] at hl ⊢
  let χ (t : Fin d.length → Bool) (x : Q.levi) :=
    (d.orient t).angularTrace 0 (C.lie x.val)
  exact hX.transfer_line Q.leviPairPresentation.linearReductivity
    (χ := χ b) (ψ := χ b') (Q.angular_mutual k hd hk hne he hb hx hZ) hl

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
