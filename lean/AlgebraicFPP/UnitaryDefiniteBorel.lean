import AlgebraicFPP.UnitaryDefiniteUnits
import AlgebraicFPP.UnitaryFrontParameter
import AlgebraicFPP.Symplectic.BlockEvaluation

/-! The Borel character on the sum of a lowering and a compact matrix unit. -/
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

/-- The triangular combination used for the $ij$-entry belongs
to the prescribed split Borel whenever $i\leq j$. -/
theorem triangular_definite (s : ℂ) (i j : Fin (r)) (hij : i ≤ j) :
    (Q.definiteUnit k (-s) s i j + Q.definiteUnit k s s i j).val ∈ Q.borel := by
  let X := Q.definiteUnit k (-s) s i j + Q.definiteUnit k s s i j
  refine (Q.borel_entries _).mpr ⟨X.property,?_⟩
  intro u v h
  change Q.splitCoordinates ((Q.definiteUnit k (-s) s i j).val +
    (Q.definiteUnit k s s i j).val) u v = 0
  rw [map_add,Q.split_definiteUnit,Q.split_definiteUnit,(a₀).triangular_unit,
    Matrix.add_apply,Matrix.smul_apply]
  have he : ¬ ((a₀).first i = u ∧ (a₀).first j = v) := by
    rintro ⟨rfl,rfl⟩
    rw [order_first,order_first] at h
    exact (not_lt.mpr hij) h
  have he' : ¬ ((a₀).first i = u ∧ (a₀).last j = v) := by
    rintro ⟨rfl,rfl⟩
    exact (not_lt.mpr (front_lt_back d Q.order k i j).le) h
  simp only [Matrix.single_apply,if_neg he,if_neg he',smul_zero,add_zero]

theorem triangular_differential
    (hb : (d.block k).topSize = (d.block k).bottomSize)
    (s : ℂ) (i j : Fin (r)) (b : Q.borel)
    (he : (Q.definiteUnit k (-s) s i j + Q.definiteUnit k s s i j).val = b.val) :
    Q.inducingDifferential b =
      if i = j then ((d.block k).exponent i : ℂ) + (((r) - (i.val + 1) : ℕ) : ℂ) +
        ((d.leviContent k : ℂ) + 1/2) else 0 := by
  let w (l : I) : ℂ := ((d.leviContent (Q.order l).1 + d.splitExponent (Q.order l) +
    d.splitRho (Q.order l) : ℝ) : ℂ)
  change ∑ l, w l * Q.splitCoordinates b.val l l = _
  rw [← he]
  change ∑ l, w l * Q.splitCoordinates ((Q.definiteUnit k (-s) s i j).val +
    (Q.definiteUnit k s s i j).val) l l = _
  rw [map_add,Q.split_definiteUnit,Q.split_definiteUnit,triangular_trace d Q.order k w]
  split
  · dsimp only [w]
    rw [Complex.ofReal_add,Complex.ofReal_add,front_exponent d Q.order k i,
      front_rho d Q.order k hb i,order_first]
    dsimp only
    ring
  rfl

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
