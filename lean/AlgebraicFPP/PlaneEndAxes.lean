import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSkewTrace

/-! Enumeration of the positive pairs at the orthogonal end. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd
variable {ι Ω g : Type} [LieRing g] [LieAlgebra ℂ g]
    {d h : ι → ℝ} {H : g}


/-- On the zero block of the first grading, the negative space has dimension
two. The common zero space consists of the remaining odd axes. -/
structure EndAxes (d h : ι → ℝ) (Ω : Type) where
  neg : Bool ↪ ι
  res : Ω ↪ ι
  dneg : ∀ i, d (neg i) = 0
  hneg : ∀ i, h (neg i) = -1
  dres : ∀ i, d (res i) = 0
  hres : ∀ i, h (res i) = 0
  negative : ∀ i, h i < 0 → ∃ t, i = neg t
  small : ∀ i, d i = 0 → 0 ≤ h i → h i < 1 → ∃ t, i = res t

namespace EndAxes
variable (B : EndAxes d h Ω)

def left : Option (Bool × Ω) → ι
  | none => B.neg false
  | some (a,_) => B.neg a

def right : Option (Bool × Ω) → ι
  | none => B.neg true
  | some (_,i) => B.res i

theorem disjoint (i : Bool) (k : Ω) : B.neg i ≠ B.res k := by
  intro e
  have h := B.hneg i
  rw [e,B.hres] at h
  norm_num at h

theorem pair_neg {p q : ι} (hn : h p < 0) (hne : p ≠ q)
    (hz : d p + d q = 0) (hdeg : h p + h q < 0) :
    ∃ k, (p = B.left k ∧ q = B.right k) ∨ (q = B.left k ∧ p = B.right k) := by
  obtain ⟨s,rfl⟩ := B.negative p hn
  rw [B.dneg,zero_add] at hz
  rw [B.hneg] at hdeg
  rcases lt_or_ge (h q) 0 with hq|hq
  · obtain ⟨t,rfl⟩ := B.negative q hq
    refine ⟨none,?_⟩
    cases s <;> cases t <;> simp_all [left,right]
  obtain ⟨t,rfl⟩ := B.small q hz hq (by linarith)
  exact ⟨some (s,t),Or.inl ⟨rfl,rfl⟩⟩

def pairs : PositivePairs d h (Option (Bool × Ω)) where
  a := B.left
  b := B.right
  unique := by
    rintro (_|⟨a,i⟩) (_|⟨b,j⟩) ha hb
    · rfl
    · exact (B.disjoint _ _ hb).elim
    · exact (B.disjoint _ _ hb.symm).elim
    · rw [B.neg.injective ha,B.res.injective hb]
  oriented := by
    rintro (_|⟨a,i⟩) (_|⟨b,j⟩) ha hb
    · exact Bool.false_ne_true (B.neg.injective ha)
    · exact B.disjoint _ _ ha
    · exact B.disjoint _ _ hb.symm
    · exact B.disjoint _ _ ha
  supported := by rintro (_|⟨a,i⟩) <;> simp [left,right,B.dneg,B.dres]
  pos := by rintro (_|⟨a,i⟩) <;> norm_num [left,right,B.hneg,B.hres]
  full := by
    intro p q hne hz hh
    rcases lt_or_ge (h p) 0 with hp|hp
    · exact B.pair_neg hp hne hz hh
    obtain ⟨k,e⟩ := B.pair_neg (q := p) (p := q) (by linarith) hne.symm
      (by rwa [add_comm]) (by rwa [add_comm])
    exact ⟨k,e.symm⟩

theorem sum [Fintype Ω] :
    ∑ i, (↑(-(h (B.pairs.a i) + h (B.pairs.b i))):ℂ) =
      2 + 2*(Fintype.card Ω:ℂ) := by
  rw [Fintype.sum_option]
  simp [pairs,left,right,B.hneg,B.hres,Fintype.card_prod]
  ring

#print axioms sum
end EndAxes
end ClassicalFPP.SectionSeven.PlaneEnd
