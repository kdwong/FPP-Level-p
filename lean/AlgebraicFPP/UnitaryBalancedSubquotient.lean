import AlgebraicFPP.UnitaryInvariantBalanced
import ClassicalFPP.HermitianFormRestriction
import SharedGK.Subquotients.Subobjects

/-! The balanced sign calculation descends through an arbitrary subquotient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

variable {b : Fin d.length → Bool} {s : ℂ}
  {X Y Z : Representations.{0} Q.leviPair}
variable {Γ : PairConjugation Q.leviPair}

/-- On every subquotient of the ordinary series on which the
angular line is positive, the indicated neighboring type is negative
in some direction. No assumption on the other constituents is made. -/
theorem subquotient_negative (hd : d.IsValid)
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    {i : Fin (r)} (hi : BalancedTrace.Boundary (d.block k).exponent i)
    (hs : s*s = 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2 - (a : ℂ))
    (hZ : Q.IsPrincipalSeries Z) (hX : X.IsSubquotient Z)
    {v : X.V} (hv : Q.AngularVector b X.action v)
    (hΓ : ∀ x : Q.levi, (Γ.lie x).val = F.conjugation.lie x.val)
    (H : X.InvariantHermitianForm Γ) (hp : 0 < (H.toForm v v).re) :
    ∃ t, Q.NeighborFamily k b s X.action t ∧ ∃ i j, (H.toForm (t i j) (t i j)).re < 0 := by
  obtain ⟨U,ι,π,hι,hπ⟩ := hX
  let χ (x : Q.levi) := (d.orient b).angularTrace 0 (C.lie x.val)
  have hv' : X.CompactEigen χ v := hv
  obtain ⟨u,hu,hu'⟩ := hv'.lift Q.leviPairPresentation.linearReductivity π hπ
  have hp' : 0 < ((H.pullback π).toForm u u).re := by
    change 0 < (H.toForm (linearMap π u) (linearMap π u)).re
    rw [hu]
    exact hp
  obtain ⟨t,ht,l,m,hn⟩ := Q.invariant_balanced_negative k hd hb hi hs ha ha' ho
    hZ LieHom.id (linearMap ι) hι (fun x w ↦ (morphism_intertwines ι).1 x w)
    (v := u) hu' (fun x y e ↦ Subtype.ext ((hΓ x).trans e)) (H.pullback π) hp'
  have ht' := Q.map_neighbor k (σ := X.action) ht (linearMap π)
    (fun x w ↦ (morphism_intertwines π).1 x w)
  exact ⟨_,ht',l,m,hn⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
