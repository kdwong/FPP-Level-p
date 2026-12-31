import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFourColumns
import AlgebraicFPP.PlaneWallProjection
import AlgebraicFPP.PlaneBlockProjector

/-! The defining eigenspaces for an arbitrary list of positive planes. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}


namespace PairedLines
open SectionSeven.Axes SectionSeven.SignedOrder
variable {r n : ℕ} {R : PairedLines (Fin r × Bool) J}
  (S : Signed R Q 1) (b : Fin n ↪ Fin r)

def positiveList (b : Fin n ↪ Fin r) : (Fin n × Bool) ↪ (Fin r × Bool) :=
  ⟨fun u ↦ (b u.1,u.2),by rintro ⟨i,u⟩ ⟨j,v⟩ h; simpa using h⟩

def partLines (R : PairedLines (Fin r × Bool) J) (b : Fin n ↪ Fin r) :
    PairedLines (Fin n × Bool) J where
  u := (positiveList b).trans R.u
  v := (positiveList b).trans R.v
  disjoint _ _ := R.disjoint _ _

def Signed.onList : Signed (R.partLines b) Q 1 where
  hs _ := one_mul _
  symm := S.symm
  invol := S.invol
  sign := S.sign
  square := S.square
  pos j _ := S.pos j _
  neg j _ := S.neg j _

def planeDiagonal (x : Fin n → ℝ) : Matrix (Fin n × Bool) (Fin n × Bool) ℂ :=
  Matrix.diagonal fun i ↦ (x i.1:ℂ)

local notation "W" => (S.onList b).pair.frame

theorem Signed.gl_grade (x : Fin r → ℝ) (hx : ∀ i, i ∉ Set.range b → x i = 0) :
    (W).gl (planeDiagonal (x ∘ b)) = R.grade x := by
  have e (i : Fin n × Bool) (z : ℂ) :
      single i i z = z • single i i (1:ℂ) := by
    ext p q
    simp [single_apply,mul_ite]
  rw [planeDiagonal,←Matrix.sum_single_eq_diagonal,map_sum,Fintype.sum_prod_type,grade]
  refine Fintype.sum_of_injective b b.injective _ _ ?_ ?_
  · intro i hi
    rw [hx i hi,Complex.ofReal_zero,zero_smul]
  intro i
  rw [block,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [e,map_smul,Signed.diagonal,Pi.one_apply,one_smul]
  rfl

theorem Signed.gl_circle (i : Fin n) :
    (W).gl (skewUnit (i,true) (i,false)) = R.circle (b i) := by
  rw [Signed.rotation,Pi.one_apply,Pi.one_apply,one_mul,one_smul]
  rfl

variable {y : Fin r → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hb : ∀ i, i ∈ Set.range b ↔ 0 < y i)

def indicator (v : ℝ) : ℝ := if 0 < v then 1 else 0

include hy in
theorem indicator_eigen (p : Spaces r) :
    eigenvalue (indicator ∘ y) p = Real.sign (eigenvalue y p) := by
  rcases p with _|(i|i)
  · exact Real.sign_zero.symm
  · change indicator (y i) = Real.sign (y i)
    rcases (hy i).eq_or_lt with e|e
    · simp [←e,indicator]
    simp [indicator,e,Real.sign_of_pos e]
  change -indicator (y i) = Real.sign (- y i)
  rcases (hy i).eq_or_lt with e|e
  · simp [←e,indicator]
  simp [indicator,e,Real.sign_of_neg (neg_neg_of_pos e)]

include hb in
theorem Signed.gl_indicator : (W).gl 1 = R.grade (indicator ∘ y) := by
  have e : planeDiagonal ((indicator ∘ y) ∘ b) = 1 := by
    rw [planeDiagonal,←Matrix.diagonal_one]
    congr 1
    funext i
    simp [indicator,(hb _).mp (Set.mem_range_self i.1)]
  rw [←e]
  exact S.gl_grade b _ fun i hi ↦ if_neg (mt (hb i).mpr hi)

include hy hb in
theorem Signed.commutes (X : Matrix J J ℂ) (hX : ⁅R.grade y,X⁆ = 0) :
    ⁅(W).gl 1,X⁆ = 0 := by
  rw [S.gl_indicator b hb]
  exact (R.weights y).commutes (R.weights (indicator ∘ y))
    (fun i j h ↦ by rw [indicator_eigen hy,indicator_eigen hy,h]) _ hX

#print axioms Signed.commutes
end PairedLines
end ClassicalFPP.OrdinaryGrading
