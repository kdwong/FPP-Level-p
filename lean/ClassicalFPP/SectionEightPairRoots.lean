import ClassicalFPP.SectionEightRootCounts
import ClassicalFPP.SignedRowRoots

/-! The two families of positive roots of type D in compact coordinates. -/
noncomputable section
open scoped Classical
open Module
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}


def pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2

@[simp] theorem mem_pairs (p : (Fin n) × (Fin n)) : p ∈ pairs n ↔ p.1 < p.2 := by simp [pairs]

variable (e : Basis (Fin n) ℂ V)

def difference (p : (Fin n) × (Fin n)) : V := e p.1 - e p.2

def sumRoot (s : (Fin n) → (Fin n) → ℝ) (p : (Fin n) × (Fin n)) : V := (s p.1 p.2 : ℂ) • (e p.1 + e p.2)

theorem difference_inj : Set.InjOn (difference e) (pairs n) := by
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab he
  have hi : i < j := (mem_pairs _).mp hij
  have ha : a < b := (mem_pairs _).mp hab
  have hf := congrArg (fun v ↦ e.repr v i) he
  simp only [difference,map_sub,Finsupp.sub_apply,Basis.repr_self,Finsupp.single_apply,
    hi.ne.symm,↓reduceIte] at hf
  have he₁ : a = i := by
    by_contra hn
    rw [if_neg hn] at hf
    split at hf <;> norm_num at hf
  subst a
  change e i - e j = e i - e b at he
  rw [sub_right_inj] at he
  rw [e.injective he]

theorem sumRoot_support {s : (Fin n) → (Fin n) → ℝ} {i j : (Fin n)} (h : s i j ≠ 0) (hij : i < j) (k : (Fin n)) :
    e.repr (sumRoot e s (i,j)) k ≠ 0 ↔ k = i ∨ k = j := by
  have hn : (s i j : ℂ) ≠ 0 := by exact_mod_cast h
  simp only [sumRoot,map_smul,Finsupp.smul_apply,smul_eq_mul,map_add,Finsupp.add_apply,
    Basis.repr_self,Finsupp.single_apply]
  rcases eq_or_ne i k with rfl|hi
  · simp [hn,hij.ne.symm]
  rcases eq_or_ne j k with rfl|hj
  · simp [hn,hij.ne]
  simp [hi,hj,hi.symm,hj.symm]

theorem sumRoot_inj {s : (Fin n) → (Fin n) → ℝ} (h : ∀ i j, i < j → s i j ≠ 0) :
    Set.InjOn (sumRoot e s) (pairs n) := by
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab he
  have hi : i < j := (mem_pairs _).mp hij
  have ha : a < b := (mem_pairs _).mp hab
  have he' (k : (Fin n)) : (k = i ∨ k = j) ↔ k = a ∨ k = b := by
    rw [← sumRoot_support e (h i j hi) hi,he,sumRoot_support e (h a b ha) ha]
  have h₁ := (he' i).mp (.inl rfl)
  have h₂ := (he' j).mp (.inr rfl)
  exact Prod.ext (show i = a by omega) (show j = b by omega)

theorem difference_disjoint_sumRoot {s : (Fin n) → (Fin n) → ℝ} (h : ∀ i j, i < j → s i j ≠ 0) :
    Disjoint ((pairs n).image (difference e)) ((pairs n).image (sumRoot e s)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hw
  let mass : V →ₗ[ℂ] ℂ := e.constr ℂ fun _ ↦ 1
  have hmass (i : (Fin n)) : mass (e i) = 1 := Basis.constr_basis _ _ _ _
  have hf := congrArg mass he
  have hn : (s q.1 q.2 : ℂ) ≠ 0 := by exact_mod_cast h _ _ ((mem_pairs q).mp hq)
  simp only [sumRoot,difference,map_sub,map_add,map_smul,hmass,smul_eq_mul,sub_self] at hf
  exact hn (by linear_combination hf / 2)

end ClassicalFPP.SectionEight
