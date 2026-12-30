import ClassicalFPP.SectionNineEuclidean

/-! Permutation invariance determines the trace pairing on traceless
diagonal matrices, up to a positive factor. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)

/-- Projection of a diagonal matrix unit onto the trace-zero subspace. -/
def diagonalUnit (j : Fin (n+1)) : Diagonal n := project n (Pi.single j 1)

theorem diagonal_expansion (v : Diagonal n) :
    ∑ i, v.val i • diagonalUnit i = v := by
  have he : ∑ i, v.val i • (Pi.single i (1 : ℝ) : I → ℝ) = v.val := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h : ∑ i, v.val i = 0 := v.property
  unfold diagonalUnit
  simp only [← map_smul,← map_sum,he]
  apply Subtype.ext
  funext i
  simp [project,h]

/-- All off-diagonal entries of a permutation-invariant matrix coincide. -/
private theorem constant_off_diagonal {ι : Type*} [DecidableEq ι]
    (b : ι → ι → ℝ) (hs : ∀ a c i j, b (Equiv.swap a c i) (Equiv.swap a c j) = b i j)
    {p q i j : ι} (hpq : p ≠ q) (hij : i ≠ j) : b i j = b p q := by
  let k := Equiv.swap i p j
  have hpk : p ≠ k := by
    simpa [k] using (Equiv.swap i p).injective.ne hij
  have h₁ : b p k = b i j := by simpa [k] using hs i p i j
  have h₂ : b p q = b p k := by
    simpa only [Equiv.swap_apply_of_ne_of_ne hpk hpq,Equiv.swap_apply_left] using hs k q p k
  exact h₁.symm.trans h₂.symm

/-- A permutation-invariant positive pairing on the traceless diagonal is
a positive scalar multiple of the trace. Symmetry need not be assumed. -/
theorem diagonal_trace (b : LinearMap.BilinForm ℝ (Diagonal n))
    (hs : ∀ a c i j : I, b (diagonalUnit (Equiv.swap a c i)) (diagonalUnit (Equiv.swap a c j)) =
      b (diagonalUnit i) (diagonalUnit j))
    (hp : ∀ v, v ≠ 0 → 0 < b v v) :
    ∃ t : ℝ, 0 < t ∧ ∀ u v, b u v = t * traceForm n u v := by
  by_cases h0 : ∀ v : Diagonal n, v = 0
  · exact ⟨1,one_pos,fun u v ↦ by rw [h0 u]; simp⟩
  push Not at h0
  obtain ⟨w,hw⟩ := h0
  have hdiff : ∃ p q : I, p ≠ q := by
    by_contra! h
    have hc : ∀ i, w.val i = w.val 0 := fun i ↦ congrArg w.val (h i 0)
    have ht : ∑ i, w.val i = 0 := w.property
    have hzero : w.val 0 = 0 := by
      rw [show (∑ i, w.val i) = ∑ _i : I, w.val 0 from
        Finset.sum_congr rfl (fun i _ ↦ hc i),Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left (by positivity)
    exact hw (Subtype.ext (funext fun i ↦ (hc i).trans hzero))
  obtain ⟨p,q,hpq⟩ := hdiff
  let a := b (diagonalUnit p) (diagonalUnit p)
  let c := b (diagonalUnit p) (diagonalUnit q)
  have he (i j : I) : b (diagonalUnit i) (diagonalUnit j) =
      (if j = i then a-c else 0) + c := by
    rcases eq_or_ne i j with rfl|hij
    · rw [if_pos rfl,sub_add_cancel]
      simpa [a] using (hs i p i i).symm
    · rw [if_neg hij.symm,zero_add]
      exact constant_off_diagonal (fun x y ↦ b (diagonalUnit x) (diagonalUnit y)) hs hpq hij
  have hu (i : I) (v : Diagonal n) : b (diagonalUnit i) v = (a-c) * v.val i := by
    have hv : ∑ j, v.val j = 0 := v.property
    calc
      _ = b (diagonalUnit i) (∑ j, v.val j • diagonalUnit j) :=
        congrArg (b (diagonalUnit i)) (diagonal_expansion v).symm
      _ = _ := by
        simp only [map_sum,map_smul,smul_eq_mul,he,mul_add,Finset.sum_add_distrib,
          mul_ite_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.sum_mul,hv]
        ring
  have hb (u v : Diagonal n) : b u v = (a-c) * traceForm n u v := by
    calc
      _ = b (∑ i, u.val i • diagonalUnit i) v := by rw [diagonal_expansion]
      _ = _ := by
        change _ = (a-c) * ∑ i, u.val i * v.val i
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hu,
          Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have h := hp w hw
  rw [hb] at h
  exact ⟨_,pos_of_mul_pos_left h (traceForm_pos w hw).le,hb⟩

end ClassicalFPP.SectionNine
