import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBlockCircles
import AlgebraicFPP.PlaneHyperbolicCompression

/-! The compact centralizer on an isolated plane is one-dimensional. -/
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
open SectionSeven.SignedOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ}


namespace PairedLines
open SectionSeven.Axes

open OrdinaryInduction
variable {r : ℕ} {i k : Fin r} (R : PairedLines (Fin r × Bool) J)
    {y : Fin r → ℝ} {t : ℝ}


def onPair (i : Fin r) : PairedLines Bool J where
  u := ⟨fun b ↦ R.u (i,b),fun _ _ h ↦ (Prod.mk.inj (R.u.injective h)).2⟩
  v := ⟨fun b ↦ R.v (i,b),fun _ _ h ↦ (Prod.mk.inj (R.v.injective h)).2⟩
  disjoint a b := R.disjoint _ _

variable (S : Signed R Q 1) (i : Fin r)

def Signed.two : Signed (R.onPair i) Q 1 where
  hs _ := one_mul _
  symm := S.symm
  invol := S.invol
  sign := S.sign
  square := S.square
  pos j b := S.pos j _
  neg j b := S.neg j _

local notation "F" => (Signed.two R S i).pair.frame

theorem two_scalar : (F).gl 1 = R.block i := by
  have e : (1:Matrix Bool Bool ℂ) = single true true 1 + single false false 1 := by
    ext a b
    cases a <;> cases b <;> simp [one_apply,single_apply]
  rw [e,map_add,Signed.diagonal,Signed.diagonal,Pi.one_apply,Pi.one_apply,one_smul,one_smul,
    block,Fintype.sum_bool]
  rfl

theorem two_circle : (F).gl (skewUnit true false) = R.circle i := by
  rw [Signed.rotation,Pi.one_apply,Pi.one_apply,one_mul,one_smul]
  rfl

theorem skew_two (Y : Matrix Bool Bool ℂ) (hy : Yᵀ = -Y) :
    Y = Y true false • skewUnit true false := by
  have h (a b) : Y b a = -Y a b := congrArg (fun T : Matrix Bool Bool ℂ ↦ T a b) hy
  have hh (a) : Y a a = 0 := by linear_combination (h a a)/2
  ext a b
  cases a <;> cases b <;> simp [skewUnit,single_apply,hh,h true false]

include S in
theorem supported_rotation {Y : Matrix J J ℂ} (hy : Y ∈ skewAdjointMatricesLieSubalgebra Q)
    (hk : Yᵀ = -Y) (hc : ⁅R.block i,Y⁆ = 0) (hp : R.block i * R.block i * Y = Y) :
    ∃ c : ℂ, Y = c • R.circle i := by
  rw [←R.two_scalar S i] at hc hp
  have he := (F).compressed_eq hy hc hp
  have h := (Signed.two R S i).pair.compact_restrict Y hk
  refine ⟨(F).restrict Y true false,?_⟩
  exact he.symm.trans ((congrArg (F).gl (skew_two _ h)).trans
    (by rw [map_smul,R.two_circle S i]))

#print axioms supported_rotation
end PairedLines
end ClassicalFPP.OrdinaryGrading
