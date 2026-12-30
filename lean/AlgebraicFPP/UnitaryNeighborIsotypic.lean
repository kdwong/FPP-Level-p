import AlgebraicFPP.UnitaryNeighborExpansion
import AlgebraicFPP.UnitaryAngularRectangle
import AlgebraicFPP.UnitaryCrossExtremal
import AlgebraicFPP.UnitaryLoweringEntries

/-! Identification of the negative family in the prescribed shifted compact type. -/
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
open UnitarySection
local notation "i₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "i₂" => (fun i : Fin q ↦ finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin q))
local notation "X₀" => F.representation d
local notation "μ" => d.lowestWeight
local notation "O" => (fun _ : Fin d.length ↦ false)

/-- Lowering the bottom row has direction $+$, and lowering the
top row has direction $-$. -/
def sourceSign : UnitaryDirection → ℂ
  | .plus => -1
  | .minus => 1

theorem sourceSign_sq (ε : UnitaryDirection) : sourceSign ε * sourceSign ε = 1 := by
  cases ε <;> norm_num [sourceSign]

/-- Every member of the neighboring family belongs to the isotypic
space for the indicated dominant shift, in the original compact group. -/
theorem single_neighbor_mem (hc : C.HasStandardCompactTypes)
    (hd : d.IsValid) (h : d.length = 1)
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    (hp : 0 < p) (hq : 0 < q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hν : ((μ).shift ε i j).IsDominantIntegral)
    {t : Fin (r) → Fin (r) → (X₀).V}
    (ht : Q.NeighborFamily k O (sourceSign ε) ((X₀).action.comp Q.levi.incl) t)
    (l m : Fin (r)) : t l m ∈ F.weightSpace d ((μ).shift ε i j) hν := by
  let s := sourceSign ε
  have hs := sourceSign_sq ε
  let f := (Q.neighborMap k (X := (X₀)) s t).comp C.lie.symm.toLinearMap
  have hf : AngularMap C d f := by
    intro T Y
    obtain ⟨y,rfl⟩ := C.lie.surjective Y
    have e : C.compactMatrixMap T = C.lie (P.inclusion T) := rfl
    let G := Q.neighborMap k (X := (X₀)) s t
    change (X₀).action (P.inclusion T) (G (C.lie.symm (C.lie y))) =
      d.angularTrace 0 (C.compactMatrixMap T) • G (C.lie.symm (C.lie y)) +
        G (C.lie.symm ⁅C.compactMatrixMap T,C.lie y⁆)
    rw [e,← LieEquiv.map_lie,C.lie.symm_apply_apply,C.lie.symm_apply_apply]
    exact Q.neighborMap_compact k h hb hs ht T y
  let Z := C.lie (Q.definiteUnit k (-s) s l m).val
  have he : f Z = t l m := by
    change Q.neighborMap k (X := (X₀)) s t (C.lie.symm (C.lie _)) = _
    rw [C.lie.symm_apply_apply]
    exact Q.neighborMap_unit k hs l m
  rw [← he]
  have hz (u v) (h' : Z u v ≠ 0) :=
    (Q.lowering_entries k hs l m u v h').2.2
  cases ε with
  | plus =>
    obtain ⟨h₁,h₂⟩ := plus_extremal μ i j
    have hw := hf.extremal hc hd h hp hq hν h₁ h₂
    refine hf.rectangle_mem hν (a := i₁ i) (b := i₂ j) (by simp [UnitarySection.row]) hw Z ?_
    intro u v h'
    obtain ⟨hu,hv⟩ := hz u v h'
    cases h₃ : UnitarySection.row p q u <;> cases h₄ : UnitarySection.row p q v <;>
      norm_num [h₃,h₄,sourceSign] at hu <;> norm_num [h₃,h₄,sourceSign] at hv <;>
      simp [UnitarySection.row]
  | minus =>
    obtain ⟨h₁,h₂⟩ := minus_extremal μ i j
    have hw := hf.extremal hc hd h hp hq hν h₁ h₂
    refine hf.rectangle_mem hν (a := i₂ j) (b := i₁ i) (by simp [UnitarySection.row]) hw Z ?_
    intro u v h'
    obtain ⟨hu,hv⟩ := hz u v h'
    cases h₃ : UnitarySection.row p q u <;> cases h₄ : UnitarySection.row p q v <;>
      norm_num [h₃,h₄,sourceSign] at hu <;> norm_num [h₃,h₄,sourceSign] at hv <;>
      simp [UnitarySection.row]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
