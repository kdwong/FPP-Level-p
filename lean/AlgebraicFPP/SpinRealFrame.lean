import AlgebraicFPP.SpinSignPlanes

/-! Orthogonal frames in the original real bases, allowing either ordering
of the two signature summands. -/

noncomputable section
open Matrix Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 756000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes

variable {n c : ℕ} {L R : Type}

inductive RealFrame (L R : Type) (n c : ℕ) where
  | first (u : Fin n ≃ L) (v : Fin c ≃ R)
  | second (u : Fin n ≃ R) (v : Fin c ≃ L)

namespace RealFrame

def axis : RealFrame L R n c → (Fin n ⊕ Fin c ≃ L ⊕ R)
  | .first u v => Equiv.sumCongr u v
  | .second u v => (Equiv.sumCongr u v).trans (Equiv.sumComm _ _)

def rectangle : RealFrame L R n c → (Fin n × Fin c ≃ L × R)
  | .first u v => Equiv.prodCongr u v
  | .second u v => (Equiv.prodCongr u v).trans (Equiv.prodComm _ _)

def planeStart : SpinPlanes n c → Fin n ⊕ Fin c
  | .inl p => .inl p.val.1
  | .inr p => .inr p.val.1

def planeEnd : SpinPlanes n c → Fin n ⊕ Fin c
  | .inl p => .inl p.val.2
  | .inr p => .inr p.val.2

def side : L ⊕ R → Bool
  | .inl _ => true
  | .inr _ => false

variable (f : RealFrame L R n c)

theorem side_eq (i j : Fin n ⊕ Fin c) :
    side (f.axis i) = side (f.axis j) ↔ side i = side j := by
  cases f <;> cases i <;> cases j <;> simp [axis,side]

theorem plane_side (i : SpinPlanes n c) :
    side (f.axis (planeStart i)) = side (f.axis (planeEnd i)) := by
  rw [side_eq]
  cases i <;> rfl

theorem plane_onto {i j : L ⊕ R} (h : side i = side j) (hne : i ≠ j) :
    ∃ p : SpinPlanes n c, f.axis (planeStart p) = i ∧ f.axis (planeEnd p) = j := by
  obtain ⟨i,rfl⟩ := f.axis.surjective i
  obtain ⟨j,rfl⟩ := f.axis.surjective j
  rw [side_eq] at h
  rcases i with i | i <;> rcases j with j | j
  · exact ⟨.inl ⟨(i,j),fun e ↦ hne (by change i = j at e; rw [e])⟩,rfl,rfl⟩
  · cases h
  · cases h
  · exact ⟨.inr ⟨(i,j),fun e ↦ hne (by change i = j at e; rw [e])⟩,rfl,rfl⟩

end RealFrame

variable {J : Type} [DecidableEq J]

def skewUnit (i j : J) : Matrix J J ℂ := single i j 1 - single j i 1

def symmetricUnit (i j : J) : Matrix J J ℂ := single i j 1 + single j i 1

theorem skewUnit_transpose (i j : J) : (skewUnit i j).transpose = -skewUnit i j := by
  simp [skewUnit, transpose_single,neg_sub]

theorem skewUnit_support (b : J → Bool) {i j : J} (h : b i = b j) :
    ∀ s t, b s ≠ b t → skewUnit i j s t = 0 := by
  intro s t hn
  have h₁ : ¬ (i = s ∧ j = t) := fun e ↦ hn (by rw [← e.1,← e.2,h])
  have h₂ : ¬ (j = s ∧ i = t) := fun e ↦ hn (by rw [← e.1,← e.2,h])
  simp only [skewUnit, Matrix.sub_apply, Matrix.single_apply, if_neg h₁, if_neg h₂, sub_self]

theorem skewUnit_sum [Fintype J] {M : Matrix J J ℂ} (h : M.transpose = -M) :
    ∑ i, ∑ j, M i j • skewUnit i j = M + M := by
  simp only [skewUnit,smul_sub,Matrix.smul_single,smul_eq_mul,mul_one,Finset.sum_sub_distrib]
  have hs := (matrix_eq_sum_single M).symm
  have ht := congrArg Matrix.transpose hs
  simp only [Matrix.transpose_sum,transpose_single,h] at ht
  rw [hs,ht,sub_neg_eq_add]

theorem span_of_skewUnits [Fintype J]
    {V I : Type} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] Matrix J J ℂ) (ht : Function.Injective T)
    (b : J → Bool) (hsk : ∀ v, (T v).transpose = -T v)
    (hb : ∀ v i j, b i ≠ b j → T v i j = 0)
    (D : I → V) (hd : ∀ i j, b i = b j → i ≠ j → ∃ r, T (D r) = skewUnit i j) :
    Submodule.span ℂ (Set.range D) = ⊤ := by
  let S := Submodule.span ℂ (Set.range D)
  refine top_unique fun v _ ↦ ?_
  have hv : T v + T v ∈ S.map T := by
    rw [← skewUnit_sum (hsk v)]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases h : b i = b j
    · by_cases e : i = j
      · simp [e,skewUnit]
      obtain ⟨r,hr⟩ := hd i j h e
      exact (S.map T).smul_mem _ ⟨_,Submodule.subset_span (Set.mem_range_self r),hr⟩
    simp [hb v i j h]
  have h₂ : (2 : ℂ) • v ∈ S := by
    rw [two_smul]
    obtain ⟨w,hw,he⟩ := hv
    rw [← map_add] at he
    exact ht he ▸ hw
  exact (S.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp h₂

end ClassicalFPP.SectionSeven.Axes
