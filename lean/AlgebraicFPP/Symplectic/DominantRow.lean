import AlgebraicFPP.Symplectic.RationalPieriWeight
import AlgebraicFPP.Symplectic.DominantInduction
import AlgebraicFPP.Symplectic.PieriBoxes
import ClassicalFPP.TrivialRationalCompactType
import ClassicalFPP.ProductPairRestrictions

/-! Existence of a simple rational compact module for every dominant integral row. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}


open private atPoint_trivial from ClassicalFPP.ProductPairRestrictions

theorem zero_row (m : ℕ) : RowHighest (SectionFive.trivialRationalCompactType A[m]) 0 := by
  let v : Fin 1 → ℂ := fun _ ↦ 1
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨v,hv,?_,?_⟩
  · intro g t _
    simp only [Pi.zero_apply,zpow_zero,Finset.prod_const_one,one_smul]
    exact atPoint_trivial _ _
  intro g _
  exact atPoint_trivial _ _

theorem exists_row (a : Fin n → ℤ) (ha : Antitone a) :
    ∃ τ : CompactType A[n], RowHighest τ a := by
  refine dominant_induction (fun b ↦ ∃ τ : CompactType A[n], RowHighest τ b) ⟨_,zero_row n⟩
    ?_ ?_ a ha
  · rintro b i hb hi ⟨τ,hτ⟩
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      exact constituent_of_root_conditions (centralNativeCompactDefining (m+1)) b (up b i)
        hb τ hτ _ (up_conditions b i hi)
  rintro b i hb hi ⟨τ,hτ⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    exact constituent_of_root_conditions (dualDefining (m+1)) b (down b i)
      hb τ hτ _ (down_conditions b i hi)

end ClassicalFPP.UnitaryPieri
