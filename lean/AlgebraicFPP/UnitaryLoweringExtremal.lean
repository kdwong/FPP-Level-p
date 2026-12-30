import AlgebraicFPP.UnitaryLoweringOffBlock
import AlgebraicFPP.UnitaryLoweringCharacter
import AlgebraicFPP.UnitaryExtremalOperator
import AlgebraicFPP.UnitaryShiftIdentity
import AlgebraicFPP.UnitaryBlockDiagonal

/-! The exact difference of lowest weights and the compact root conditions. -/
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
open SectionFour RationalComodule Representations UnitarySection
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
local notation "Uₗ" => UniversalEnvelopingAlgebra ℂ Q.levi
local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₗ" => UniversalEnvelopingAlgebra.ι ℂ (L := Q.levi)
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
variable {s : ℂ} {a : UniversalEnvelopingAlgebra ℂ Q.levi} {b b' : Fin d.length → Bool}

private theorem angular_single_zero (d : UnitaryBlockDatum p q) {u v : I} (hne : u ≠ v) :
    d.angularTrace 0 (single u v 1) = 0 := by
  have h (i : I) : (single u v (1 : ℂ)) i i = 0 :=
    single_apply_of_ne _ _ _ _ _ (fun e ↦ hne (e.1.trans e.2.symm))
  simp [UnitaryBlockDatum.angularTrace,PolarRestriction.weightedTrace,h]

/-- A compact root lying in the Levi has zero angular character. -/
theorem lowering_same_block {T : Uₐ}
    (hT : ∀ x : Q.levi, (∃ J, Q.leviPair.inclusion J = x) →
      ⁅ιₐ x.val,T⁆ = ((d.orient b').angularTrace 0 (C.lie x.val) -
        (d.orient b).angularTrace 0 (C.lie x.val)) • T)
    {u v : I} (hne : u ≠ v) (hr : UnitarySection.row p q u = UnitarySection.row p q v)
    (he : d.coordinateBlock u = d.coordinateBlock v) :
    ⁅ιₐ (C.lie.symm (single u v 1)),T⁆ = 0 := by
  let x : Q.levi := ⟨C.lie.symm (single u v 1),by
    rw [Q.levi_entries,C.lie.apply_symm_apply]
    intro i j h
    exact single_apply_of_ne _ _ _ _ _ (fun e ↦ h (by rw [← e.1,← e.2,he]))⟩
  have hx : C.lie x.val = single u v 1 := C.lie.apply_symm_apply _
  have hc : ∃ J, Q.leviPair.inclusion J = x := by
    rw [Q.compact_levi,hx]
    intro i j h
    exact single_apply_of_ne _ _ _ _ _ (fun e ↦ h (by rw [← e.1,← e.2,hr]))
  have h := hT x hc
  rw [hx,angular_single_zero _ hne,angular_single_zero _ hne,sub_self,zero_smul] at h
  exact h

/-- The radical and exterior shifts cancel in the difference of
the two diagonal characters. -/
theorem lowering_diagonal (hd : d.IsValid) {T : Uₐ}
    (hT : ∀ x : Q.levi, (∃ J, Q.leviPair.inclusion J = x) →
      ⁅ιₐ x.val,T⁆ = ((d.orient b').angularTrace 0 (C.lie x.val) -
        (d.orient b).angularTrace 0 (C.lie x.val)) • T)
    (z : (I) → ℂ) :
    ⁅ιₐ (C.lie.symm (diagonal z)),T⁆ =
      ((∑ i, (d.orient b').lowestWeight.matrixEntry i * z i) -
        ∑ i, (d.orient b).lowestWeight.matrixEntry i * z i) • T := by
  obtain ⟨H,hH⟩ := Q.block_diagonal z
  let x := Q.leviPair.inclusion H
  have hx : C.lie x.val = diagonal z :=
    (congrArg C.lie (DFunLike.congr_fun Q.levi_inclusion.1 H)).trans hH
  have h := hT x ⟨H,rfl⟩
  rw [hx] at h
  rw [show C.lie.symm (diagonal z) = x.val by rw [← hx,C.lie.symm_apply_apply],h]
  apply congrArg (fun z : ℂ ↦ z • T)
  have h₁ := (d.orient b).lowest_diagonal_identity (d.orient_valid hd b) z
  have h₂ := (d.orient b').lowest_diagonal_identity (d.orient_valid hd b') z
  change d.compactSum z + _ = _ + d.radicalSum z at h₁ h₂
  linear_combination h₁ - h₂

/-- The lowering determinant has the prescribed extremal weight
for the two compact rows. -/
theorem lowering_extremal (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hs : s*s = 1)
    (hm : a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s))))
    (ha : IsDeterminant (Q.loweringEntries k s) a)
    (ho : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2)
    (ho' : (((d.orient b').block k).orientationOffset : ℂ) * s = -(1/2))
    (he : ∀ l, l ≠ k → b l = b' l) :
    C.ExtremalOperator (d.orient b).lowestWeight (d.orient b').lowestWeight
      (Q.leviToAmbient a) := by
  have h := Q.lowering_compact_character k (balanced d k hd hk) hs hm ha ho ho' he
  refine ⟨Q.lowering_diagonal hd h,?_⟩
  intro i j hij hr
  by_cases e : d.coordinateBlock i = d.coordinateBlock j
  · exact .inl (Q.lowering_same_block h hij hr e)
  exact Q.lowering_opposite_off k hs hm i j hr e

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
