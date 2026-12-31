import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedFrame
import AlgebraicFPP.PlaneLineBlocks

/-! Signed pairs of columns in a signature basis. -/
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
open SectionSeven.Axes

def cols (u : ι ↪ J) (σ : ι → ℂ) : Matrix J ι ℂ :=
  of fun j i ↦ if j = u i then σ i else 0

variable {σ τ : ι → ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem gram (u v : ι ↪ J) (i j : ι) :
    ((cols u σ)ᵀ * cols v τ) i j = if u i = v j then σ i * τ j else 0 := by
  simp [Matrix.mul_apply,cols,ite_mul,Finset.sum_ite_eq',mul_ite,eq_comm]

omit [Fintype ι] in
theorem unit_cols (u : ι ↪ J) (h : ∀ i, σ i * σ i = 1) :
    (cols u σ)ᵀ * cols u σ = 1 := by
  ext i j
  rw [gram,one_apply]
  by_cases e : i = j
  · subst j; simp [h]
  simp [e]

def columnSign (Q : Matrix J J ℂ) (u : ι ↪ J) (c : ℂ) : Prop :=
  ∀ j i, Q j (u i) = if j = u i then c else 0

omit [Fintype ι] [DecidableEq ι] in
theorem signed_cols (u : ι ↪ J) (σ : ι → ℂ) {c : ℂ} (h : columnSign Q u c) :
    Q * cols u σ = c • cols u σ := by
  ext j i
  simp [Matrix.mul_apply,cols,mul_ite,Finset.sum_ite_eq',h j i,ite_mul]

theorem cols_single (u v : ι ↪ J) (σ τ : ι → ℂ) (i j : ι) :
    cols u σ * single i j (1:ℂ) * (cols v τ)ᵀ =
      (σ i * τ j) • single (u i) (v j) (1:ℂ) := by
  ext p q
  rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases hp : p = u i <;> by_cases hq : q = v j <;>
      simp [cols,single_apply,hp,hq,eq_comm]
  intro k _ h
  simp [h]

structure Signed (L : PairedLines ι J) (Q : Matrix J J ℂ) (σ : ι → ℂ) where
  hs : ∀ i, σ i * σ i = 1
  symm : Qᵀ = Q
  invol : Q * Q = 1
  sign : ℂ
  square : sign * sign = 1
  pos : columnSign Q L.u sign
  neg : columnSign Q L.v (-sign)

namespace Signed
variable {L : PairedLines ι J} (S : Signed L Q σ)

def pair : PairedFrame Q ι where
  E := cols L.u 1
  T := cols L.v σ
  unitE := unit_cols _ (fun _ ↦ one_mul _)
  unitT := unit_cols _ S.hs
  orth := Matrix.ext fun i j ↦ (gram _ _ i j).trans (if_neg (L.disjoint i j))
  symm := S.symm
  invol := S.invol
  sign := S.sign
  hs := S.square
  qe := signed_cols _ _ S.pos
  qt := (signed_cols _ _ S.neg).trans (neg_smul _ _)

theorem diagonal (i : ι) :
    S.pair.frame.gl (single i i 1) = σ i • L.axis i := by
  rw [PairedFrame.symmetric _ _ (by rw [transpose_single])]
  change cols L.u 1 * _ * (cols L.v σ)ᵀ + cols L.v σ * _ * (cols L.u 1)ᵀ = _
  rw [cols_single,cols_single,Pi.one_apply,one_mul,mul_one,← smul_add]
  rfl

theorem rotation (i j : ι) : S.pair.frame.gl (skewUnit i j) =
    skewUnit (L.u i) (L.u j) + (σ i * σ j) • skewUnit (L.v i) (L.v j) := by
  rw [PairedFrame.skew _ _ (by rw [skewUnit,transpose_sub,transpose_single,transpose_single,neg_sub])]
  change cols L.u 1 * _ * (cols L.u 1)ᵀ + cols L.v σ * _ * (cols L.v σ)ᵀ = _
  simp only [skewUnit,Matrix.mul_sub,Matrix.sub_mul,cols_single,Pi.one_apply,one_mul,one_smul,
    mul_comm (σ j) (σ i),smul_sub]

#print axioms pair
#print axioms rotation
end Signed
end PairedLines
end ClassicalFPP.OrdinaryGrading
