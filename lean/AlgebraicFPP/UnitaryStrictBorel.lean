import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiniteBorel

/-! The strictly triangular combination on a balanced unitary block. -/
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

/-- The complementary triangular combination lies in the nilradical,
so that its inducing differential is zero. -/
theorem strict_definite {s : ℂ} (hs : s*s = 1) (i j : Fin (r)) (hji : j < i) :
    ∃ b : Q.borel,
      (Q.definiteUnit k (-s) s i j - Q.definiteUnit k (-s) (-s) i j).val = b.val ∧
        Q.inducingDifferential b = 0 := by
  let X := Q.definiteUnit k (-s) s i j - Q.definiteUnit k (-s) (-s) i j
  have hm : Q.splitCoordinates X.val =
      s • Matrix.single ((a₀).first i) ((a₀).last j) 1 - Matrix.single ((a₀).last i) ((a₀).last j) 1 := by
    change Q.splitCoordinates ((Q.definiteUnit k (-s) s i j).val -
      (Q.definiteUnit k (-s) (-s) i j).val) = _
    rw [map_sub,Q.split_definiteUnit,Q.split_definiteUnit,
      (a₀).unit_expansion,(a₀).unit_expansion,neg_mul_neg,neg_mul,hs]
    module
  have hz (u v : I) (h : (Q.order v).2.val ≤ (Q.order u).2.val) :
      Q.splitCoordinates X.val u v = 0 := by
    have h₁ : ¬ ((a₀).first i = u ∧ (a₀).last j = v) := by
      rintro ⟨rfl,rfl⟩
      exact (not_le.mpr (front_lt_back d Q.order k i j)) h
    have h₂ : ¬ ((a₀).last i = u ∧ (a₀).last j = v) := by
      rintro ⟨rfl,rfl⟩
      rw [order_last,order_last] at h
      change (front d k j).rev.val ≤ (front d k i).rev.val at h
      simp only [Fin.val_rev,front] at h
      omega
    simp [hm, Matrix.single_apply, h₁, h₂]
  let b : Q.borel := ⟨X.val,(Q.borel_entries _).mpr ⟨X.property,fun u v h ↦ hz u v h.le⟩⟩
  refine ⟨b,rfl,?_⟩
  unfold inducingDifferential
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  exact mul_eq_zero_of_right _ (hz u u le_rfl)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
