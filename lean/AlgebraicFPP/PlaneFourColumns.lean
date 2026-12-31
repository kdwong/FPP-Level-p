import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangePlaced

/-! Two oriented planes and their grading matrices. -/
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

variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ}


namespace PairedLines
open SectionSeven.Axes

open SectionSeven.PlaneExchange
variable {r : ℕ} {i k : Fin r} (R : PairedLines (Fin r × Bool) J)
    (hd : i ≠ k)

def circle (i : Fin r) : Matrix J J ℂ :=
  skewUnit (R.u (i,true)) (R.u (i,false)) + skewUnit (R.v (i,true)) (R.v (i,false))

def four (i k : Fin r) (j : Fin 4) : Fin r × Bool :=
  if j = 0 then (i,false) else if j = 1 then (i,true)
  else if j = 2 then (k,false) else (k,true)

def axes4 (hd : i ≠ k) : Fin 4 ↪ (Fin r × Bool) :=
  ⟨four i k,by
    intro a b
    fin_cases a <;> fin_cases b <;> simp +decide [four,hd,hd.symm]⟩

def onFour (hd : i ≠ k) : PairedLines (Fin 4) J where
  u := (axes4 hd).trans R.u
  v := (axes4 hd).trans R.v
  disjoint a b := R.disjoint _ _

variable {σ : Fin r → ℂ}
    (S : Signed R Q (fun x ↦ σ x.1))

def Signed.four (hd : i ≠ k) : Signed (R.onFour hd) Q
    (fun x ↦ σ (axes4 hd x).1) where
  hs j := S.hs (axes4 hd j)
  symm := S.symm
  invol := S.invol
  sign := S.sign
  square := S.square
  pos j t := S.pos j _
  neg j t := S.neg j _

local notation "W" => (Signed.four R S hd).pair.frame

include hd in
theorem fourEntries :
    (W).gl (E 0 0 + E 1 1) = σ i • R.block i ∧
    (W).gl (E 2 2 + E 3 3) = σ k • R.block k := by
  simp only [E,map_add,Signed.diagonal,block,Fintype.sum_bool,smul_add]
  constructor <;> rw [add_comm] <;> rfl

theorem four_grading : (W).gl M = σ i • R.block i - σ k • R.block k := by
  rw [M,map_sub,(R.fourEntries hd S).1,(R.fourEntries hd S).2]

theorem four_scalar : (W).gl 1 = σ i • R.block i + σ k • R.block k := by
  have h : (1:Mat) = (E 0 0 + E 1 1) + (E 2 2 + E 3 3) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp +decide [E,Matrix.single_apply,Matrix.one_apply]
  rw [h,map_add,(R.fourEntries hd S).1,(R.fourEntries hd S).2]

theorem four_first : (W).gl J₁ = R.circle i := by
  have e : σ i * σ i = 1 := S.hs (i,false)
  rw [J₁,Signed.rotation]
  change _ + (σ i * σ i) • _ = _
  rw [e,one_smul]
  rfl

theorem four_second : (W).gl J₂ = R.circle k := by
  have e : σ k * σ k = 1 := S.hs (k,false)
  rw [J₂,Signed.rotation]
  change _ + (σ k * σ k) • _ = _
  rw [e,one_smul]
  rfl

#print axioms four_scalar
#print axioms four_second
end PairedLines
end ClassicalFPP.OrdinaryGrading
