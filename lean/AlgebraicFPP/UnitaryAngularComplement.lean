import AlgebraicFPP.UnitaryLowerBalanced
import AlgebraicFPP.UnitaryPairedSpan

/-! The unaffected summands in a change of orientation. -/
noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (o : Fin (p+q) ≃ d.SplitSlot)
  (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p+q)
local notation "G" => d.splitGram o
local notation "a₀" => paired d o k
local notation "M" => UnitaryMatrixLie p q

/-- Operators on complementary summands commute with every definite
matrix unit of the chosen block. -/
theorem commute_off (X : M) (h : ∀ i j, (o i).1 = k ∨ (o j).1 = k → X i j = 0)
    (s t : ℂ) (i j : Fin (r)) :
    ⁅X,(a₀).unit s t i j⁆ = 0 := by
  rw [Ring.lie_def,sub_eq_zero]
  have h₁ : X * (a₀).unit s t i j = 0 := by
    ext u v
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : (o l).1 = k
    · rw [h u l (.inr hl),zero_mul]
    rw [unit_off d o k _ _ _ _ _ _ (.inl hl),mul_zero]
  rw [h₁]
  symm
  ext u v
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : (o l).1 = k
  · rw [h l v (.inl hl),mul_zero]
  rw [unit_off d o k _ _ _ _ _ _ (.inr hl),zero_mul]

end UnitaryDeterminant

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

variable {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {v : V} {b b' : Fin d.length → Bool}

/-- The lowering determinant preserves the original character on
all complementary blocks. -/
theorem angular_complement (hv : Q.AngularVector b ρ v)
    (he : ∀ l, l ≠ k → b l = b' l)
    (s : ℂ) (L : Module.End ℂ V)
    (hc : ∀ T : Module.End ℂ V, (∀ i j, ⁅T,ρ (Q.definiteUnit k (-s) s i j)⁆ = 0) → ⁅T,L⁆ = 0)
    (x : Q.levi) (hx : ∃ J, Q.leviPair.inclusion J = x)
    (hoff : ∀ i j, (Q.order i).1 = k ∨ (Q.order j).1 = k → Q.splitCoordinates x.val i j = 0) :
    ρ x (L v) = (d.orient b').angularTrace 0 (C.lie x.val) • L v := by
  have h := hc (ρ x) (by
    intro i j
    rw [← LieHom.map_lie]
    suffices ⁅x,Q.definiteUnit k (-s) s i j⁆ = 0 by rw [this,map_zero]
    apply Subtype.ext
    apply (show Function.Injective (fun z : g ↦ Q.splitCoordinates z) from
      Q.splitCoordinates.injective)
    dsimp only
    rw [LieSubalgebra.coe_bracket,LieEquiv.map_lie,Q.split_definiteUnit,
      commute_off d Q.order k _ hoff]
    exact (map_zero Q.splitCoordinates).symm)
  rw [Ring.lie_def,sub_eq_zero] at h
  have h' := LinearMap.congr_fun h v
  rw [Module.End.mul_apply,Module.End.mul_apply,hv x hx,map_smul] at h'
  rw [h',Q.oriented_angular_split,Q.oriented_angular_split]
  exact congrArg (fun c : ℂ ↦ c • L v)
    (angular_off d Q.order k _ (fun i j hj ↦ hoff i j (.inr hj)) _ _ (by
      intro l hl
      simp only [UnitaryBlockDatum.orient,he l hl]))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
