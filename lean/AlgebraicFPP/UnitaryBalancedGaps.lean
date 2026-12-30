import AlgebraicFPP.UnitaryBalancedSubquotient

/-! The two numerical alternatives and both directions for a rectangle. -/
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

/-- Both numerical alternatives of Theorem 3.2 give a boundary
exponent in the indicated block. -/
theorem boundary_exponent (hd : d.IsValid)
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    (hx : d.ParallelogramExponents k) :
    ∃ i, BalancedTrace.Boundary (d.block k).exponent i := by
  rcases hx with hx | ⟨S,hS,hx,hg⟩
  · have hn := (hd.1 k).1
    haveI : Nonempty (Fin (r)) := ⟨⟨0,by omega⟩⟩
    exact BalancedTrace.boundary_minimum hx
  obtain ⟨i,_,hi⟩ := BalancedTrace.boundary_gap (hd.1 k).2.2.2 hS hx hg
  exact ⟨i,hi⟩

/-- The two inequalities for the inward direction of a parallelogram,
on any angular subquotient, with the orientation fixed in advance. -/
theorem inward_subquotient (hd : d.IsValid)
    (hk : (d.block k).IsParallelogram) (hx : d.ParallelogramExponents k)
    (hs : s*s = 1)
    (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2)
    (hZ : Q.IsPrincipalSeries Z) (hX : X.IsSubquotient Z)
    {v : X.V} (hv : Q.AngularVector b X.action v)
    (hΓ : ∀ x : Q.levi, (Γ.lie x).val = F.conjugation.lie x.val)
    (H : X.InvariantHermitianForm Γ) (hp : 0 < (H.toForm v v).re) :
    ∃ t, Q.NeighborFamily k b s X.action t ∧ ∃ i j, (H.toForm (t i j) (t i j)).re < 0 := by
  have hb := balanced d k hd hk
  obtain ⟨i,hi⟩ := boundary_exponent k hd hb hx
  exact Q.subquotient_negative k hd hb hi hs (a := 0) le_rfl (by norm_num)
    (by simpa only [Complex.ofReal_zero,sub_zero] using ho) hZ hX hv hΓ H hp

/-- On a rectangle both signs give a negative coefficient, with the
same normalized form on the same subquotient. -/
theorem rectangular_subquotient (hd : d.IsValid) (hk : (d.block k).shape = .rectangle)
    (hx : ∀ i, 1/2 < (d.block k).exponent i)
    (hZ : Q.IsPrincipalSeries Z) (hX : X.IsSubquotient Z)
    {v : X.V} (hv : Q.AngularVector b X.action v)
    (hΓ : ∀ x : Q.levi, (Γ.lie x).val = F.conjugation.lie x.val)
    (H : X.InvariantHermitianForm Γ) (hp : 0 < (H.toForm v v).re)
    (s : ℂ) (hs : s*s = 1) :
    ∃ t, Q.NeighborFamily k b s X.action t ∧ ∃ i j, (H.toForm (t i j) (t i j)).re < 0 := by
  have hb : (d.block k).topSize = (d.block k).bottomSize := by
    have h := (hd.1 k).2.1
    rw [hk] at h
    exact h
  obtain ⟨i,hi⟩ := boundary_exponent k hd hb (.inl hx)
  have ho : (((d.orient b).block k).orientationOffset : ℂ) = 0 := by
    cases h : b k <;> simp [UnitaryBlockDatum.orient,h,UnitaryBlock.orientationOffset,
      UnitaryBlock.reversed,hk]
  exact Q.subquotient_negative k hd hb hi hs (a := 1/2) (by norm_num) le_rfl
    (by rw [ho]; norm_num) hZ hX hv hΓ H hp

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
