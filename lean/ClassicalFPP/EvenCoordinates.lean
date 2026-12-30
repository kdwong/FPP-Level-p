import AlgebraicFPP.InvariantDiagonalPolynomial

/-! A polynomial invariant under coordinate sign changes is a polynomial in the squares. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.PowerSums

variable {ι : Type} [DecidableEq ι]
local notation "V" => ι → ℂ
local notation "F" => (ι → ℂ) → ℂ

/-- Negation of a single coordinate. -/
def flipAt (i : ι) (x : V) (j : ι) : ℂ := if j = i then -x j else x j

/-- The coordinates on the quotient by sign changes at the indices in $s$. -/
def squared (s : Finset ι) (j : ι) (x : V) : ℂ :=
  if j ∈ s then (x j)^2 else x j

def coordinateAlgebra (s : Finset ι) : Subalgebra ℂ (F) :=
  Algebra.adjoin ℂ (Set.range (squared s))

variable {s : Finset ι} {i : ι} {f : (ι → ℂ) → ℂ}

theorem squared_flip (hi : i ∈ s) (hf : f ∈ coordinateAlgebra s) (x : V) :
    f (flipAt i x) = f x := by
  unfold coordinateAlgebra at hf
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    by_cases hj : j = i
    · subst j
      simp [squared,flipAt,hi]
    · simp [squared,flipAt,hj]
  | algebraMap => rfl
  | add _ _ _ _ hp hq => exact congrArg₂ (· + ·) hp hq
  | mul _ _ _ _ hp hq => exact congrArg₂ (· * ·) hp hq

/-- Separate the even and odd powers in one further coordinate. -/
theorem coordinate_parts (hi : i ∉ s) (hf : f ∈ coordinateAlgebra s) :
    ∃ p ∈ coordinateAlgebra (insert i s), ∃ q ∈ coordinateAlgebra (insert i s),
      ∀ x, f x = p x + x i * q x := by
  let B := coordinateAlgebra (insert i s)
  have hgen (j : ι) : squared (insert i s) j ∈ B := Algebra.subset_adjoin ⟨j,rfl⟩
  unfold coordinateAlgebra at hf
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    by_cases hj : j = i
    · subst j
      exact ⟨0,B.zero_mem,1,B.one_mem,fun x ↦ by simp [squared,hi]⟩
    · exact ⟨_,hgen j,0,B.zero_mem,fun x ↦ by simp [squared,hj]⟩
  | algebraMap a =>
    exact ⟨_,B.algebraMap_mem a,0,B.zero_mem,fun x ↦ by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,ha,b,hb,he⟩ := hu
    obtain ⟨c,hc,d,hd,hg⟩ := hv
    refine ⟨_,B.add_mem ha hc,_,B.add_mem hb hd,fun x ↦ ?_⟩
    simp only [Pi.add_apply,he,hg]
    ring
  | mul u v _ _ hu hv =>
    obtain ⟨a,ha,b,hb,he⟩ := hu
    obtain ⟨c,hc,d,hd,hg⟩ := hv
    refine ⟨_,B.add_mem (B.mul_mem ha hc) (B.mul_mem (hgen i) (B.mul_mem hb hd)),_,
      B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc),fun x ↦ ?_⟩
    simp only [Pi.mul_apply,Pi.add_apply,he,hg,squared,Finset.mem_insert_self,if_true]
    ring

theorem coordinate_even (hi : i ∉ s) (hf : f ∈ coordinateAlgebra s)
    (he : ∀ x, f (flipAt i x) = f x) : f ∈ coordinateAlgebra (insert i s) := by
  obtain ⟨p,hp,q,hq,h⟩ := coordinate_parts hi hf
  suffices f = p from this.symm ▸ hp
  funext x
  have h' := h (flipAt i x)
  have hm : i ∈ insert i s := Finset.mem_insert_self _ _
  rw [he,squared_flip hm hp,squared_flip hm hq,show flipAt i x i = -x i by simp [flipAt]] at h'
  linear_combination (h x + h') / 2

theorem even_coordinates [Fintype ι]
    (hf : f ∈ Algebra.adjoin ℂ (Set.range (fun i : ι ↦ fun x : ι → ℂ ↦ x i)))
    (he : ∀ i x, f (flipAt i x) = f x) :
    f ∈ Algebra.adjoin ℂ (Set.range (fun i : ι ↦ fun x : ι → ℂ ↦ x i ^ 2)) := by
  have h (t : Finset ι) : f ∈ coordinateAlgebra t := by
    induction t using Finset.induction_on with
    | empty => simpa [coordinateAlgebra,show squared (∅ : Finset ι) = (fun i x ↦ x i) by funext i x; simp [squared]] using hf
    | insert j t hj ih => exact coordinate_even hj ih (he j)
  have hu : squared (Finset.univ : Finset ι) = (fun i x ↦ x i ^ 2) := by
    funext i x
    simp [squared]
  simpa only [coordinateAlgebra,hu] using h Finset.univ

end ClassicalFPP.PowerSums
