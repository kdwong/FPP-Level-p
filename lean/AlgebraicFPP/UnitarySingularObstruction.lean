import AlgebraicFPP.UnitarySingularBorel
import AlgebraicFPP.CyclicSupplement

/-! A zero exponent separates the two orientations in the principal series. -/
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

open UnitarySingular

/-- When a paired exponent vanishes, the line of the opposite
orientation lies outside the cyclic submodule, even if the orientations
also differ on other blocks. -/
theorem angular_singular_obstruction (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hne : b k ≠ b' k) (hb : (d.orient b').IsValid)
    (hx : ¬ ∀ i, 0 < (d.block k).exponent i) (hZ : Q.IsPrincipalSeries Z)
    {v w : Z.V} (hv : Q.AngularVector b Z.action v)
    (hw : Q.AngularVector b' Z.action w) (hw₀ : w ≠ 0) : ¬ Z.InCyclic v w := by
  obtain ⟨j,hj⟩ := not_forall.mp hx
  have hpos : 0 < (r) := Nat.zero_lt_of_lt j.isLt
  let i : Fin (r) := ⟨(r) - 1,by omega⟩
  have hi : i.val + 1 = (r) := by dsimp [i]; omega
  have hz : (d.block k).exponent i = 0 :=
    le_antisymm (((hd.1 k).2.2.1 (show j ≤ i by omega)).trans (le_of_not_gt hj))
      ((hd.1 k).2.2.2 i)
  obtain ⟨s,hs,ho,ho'⟩ := opposite_parallelogram_offsets k hk hne
  obtain ⟨f,hf,_,hg⟩ := Q.principal_angular_evaluation Z hZ
  let H := Q.definiteUnit k s s i i
  let c := (d.leviContent k : ℂ) + 1/2
  have h₁ : Z.action H v = c • v := by
    rw [hv H (Q.definiteUnit_compact k hs i i)]
    dsimp only [H,c]
    rw [Q.oriented_definite_weight k b hs,if_pos rfl,ho]
  have h₂ : Z.action H w = (c-1) • w := by
    rw [hw H (Q.definiteUnit_compact k hs i i)]
    dsimp only [H,c]
    rw [Q.oriented_definite_weight k b' hs,if_pos rfl,ho']
    congr 1
    ring
  intro h
  apply hg b' hb w hw₀ hw
  apply lower_vanishes (H := Z.action H) (c := c) _ h₂
  exact h.supplement (χ := fun x ↦ (d.orient b).angularTrace 0 (C.lie x.val))
    hv _ Q.borel_compact_span (upperSpace (Z.action H) f c) (base_mem h₁)
    (Q.adjacent_stability k (balanced d k hd hk) i hi hz s hs Z.action f hf)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
