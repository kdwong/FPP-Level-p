import AlgebraicFPP.UnitaryAngularComplement

/-! Recognition of the angular vector after one change of orientation. -/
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

variable {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {v : V} {b : Fin d.length → Bool}

/-- The compact Levi algebra is spanned by the matrix units in
the two definite rows of the block and the complementary compact algebra. -/
theorem compact_of_units (hb : (d.block k).topSize = (d.block k).bottomSize)
    {s : ℂ} (hs : s*s = 1) (U : Submodule ℂ Q.levi)
    (h₁ : ∀ i j, Q.definiteUnit k s s i j ∈ U)
    (h₂ : ∀ i j, Q.definiteUnit k (-s) (-s) i j ∈ U)
    (h₃ : ∀ x : Q.levi, (∃ J, Q.leviPair.inclusion J = x) →
      (∀ i j, (Q.order i).1 = k ∨ (Q.order j).1 = k → Q.splitCoordinates x.val i j = 0) →
      x ∈ U) :
    ∀ x : Q.levi, (∃ J, Q.leviPair.inclusion J = x) → x ∈ U := by
  let t := (Q.splitCoordinates.toLieHom.comp Q.levi.incl).toLinearMap
  intro x hx
  have h : t x ∈ U.map t := by
    refine compact_span d Q.order k hb hs (U.map t) ?_ ?_ ?_
      (Q.splitCoordinates x.val) ((Q.split_levi_iff _).mp x.property) ((Q.compact_split_iff x).mp hx)
    · intro i j
      exact ⟨_,h₁ i j,Q.split_definiteUnit _ _ _ _ _⟩
    · intro i j
      exact ⟨_,h₂ i j,Q.split_definiteUnit _ _ _ _ _⟩
    intro Y hY he hz
    let y : Q.levi := ⟨Q.splitCoordinates.symm Y,(Q.split_levi_iff _).mpr (by
      rw [Q.splitCoordinates.apply_symm_apply]
      exact hY)⟩
    have hy : Q.splitCoordinates y.val = Y := Q.splitCoordinates.apply_symm_apply _
    refine ⟨y,h₃ y ((Q.compact_split_iff y).mpr ?_) ?_,hy⟩
    · rwa [hy]
    rwa [hy]
  obtain ⟨y,hy,e⟩ := h
  have eq : y = x := Subtype.ext (Q.splitCoordinates.injective e)
  exact eq ▸ hy

/-- A vector has the prescribed angular character if it has this
character separately on the two definite unitary factors of the
balanced block and on the whole complementary compact algebra. -/
theorem angular_vector_of_units
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    {s : ℂ} (hs : s*s = 1)
    (h₁ : ∀ i j, ρ (Q.definiteUnit k s s i j) v =
      (d.orient b).angularTrace 0 (C.lie (Q.definiteUnit k s s i j).val) • v)
    (h₂ : ∀ i j, ρ (Q.definiteUnit k (-s) (-s) i j) v =
      (d.orient b).angularTrace 0 (C.lie (Q.definiteUnit k (-s) (-s) i j).val) • v)
    (h₃ : ∀ x : Q.levi, (∃ J, Q.leviPair.inclusion J = x) →
      (∀ i j, (Q.order i).1 = k ∨ (Q.order j).1 = k → Q.splitCoordinates x.val i j = 0) →
      ρ x v = (d.orient b).angularTrace 0 (C.lie x.val) • v) :
    Q.AngularVector b ρ v := by
  let α := ((d.orient b).angularTrace 0).comp (C.lie.toLieHom.comp Q.levi.incl).toLinearMap
  let U := LinearMap.ker (ρ.toLinearMap.flip v - α.smulRight v)
  have hu (x : Q.levi) : x ∈ U ↔
      ρ x v = (d.orient b).angularTrace 0 (C.lie x.val) • v := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  intro x hx
  exact (hu x).mp (Q.compact_of_units k hb hs U (fun i j ↦ (hu _).mpr (h₁ i j))
    (fun i j ↦ (hu _).mpr (h₂ i j)) (fun y h h' ↦ (hu y).mpr (h₃ y h h')) x hx)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
