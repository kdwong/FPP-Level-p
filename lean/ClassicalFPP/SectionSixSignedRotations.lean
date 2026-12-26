import ClassicalFPP.SectionSixAxisPairs
import Mathlib.RepresentationTheory.Basic
import ClassicalFPP.SectionSixAxisSigns

/-! Lifting prescribed signed permutations to real rotations. -/

noncomputable section
open Module Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP.SectionSix

variable {ι V K : Type} [Fintype ι] [DecidableEq ι] [Group K] [AddCommGroup V] [Module ℂ V]

omit [DecidableEq ι] in
theorem complete_axes {J : Type} {u v : J → ι} (hu : Function.Injective u)
    (hv : Function.Injective v) : ∃ π : Equiv.Perm ι, ∀ j, π (u j) = v j := by
  let f := Function.extend u v id
  have hi : Set.InjOn f (Set.range u) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ he
    simp only [f, hu.extend_apply] at he
    exact congrArg u (hv he)
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := Finset.univ)
    (by rw [Finset.card_univ]) (by intro x _; exact Finset.mem_univ _) hi
  exact ⟨g.trans (show (↥(Finset.univ : Finset ι)) ≃ ι from
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩), fun i ↦
    (hg (u i) (Set.mem_range_self i)).trans (hu.extend_apply v id i)⟩

/-- On the given real axes every special orthogonal matrix is induced
by a compact element satisfying the specified conditions on the other axes. -/
def HasRotations (ρ : Representation ℂ K V) (b : ι → V) (P : K → Prop) : Prop :=
  ∀ M : Matrix ι ι ℝ, Mᵀ * M = 1 → M.det = 1 → ∃ k, P k ∧
    ∀ i, ρ k (b i) = ∑ j, (M j i : ℂ) • b j

def reflectVector (t : Bool) (x : V) : V := if t then -x else x

private theorem signed_orthogonal (π : Equiv.Perm ι) (v : ι → ℝ)
    (hv : ∀ i, v i * v i = 1) :
    let M := Matrix.of fun i j ↦ if π i = j then v i else 0
    Mᵀ * M = 1 := by
  intro M
  rw [mul_eq_one_comm]
  ext i j
  simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, π.injective.eq_iff, Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp [hv]
  simp [h, Ne.symm h]

variable {ρ : Representation ℂ K V} {b : ι → V} {P : K → Prop}

/-- There is at most one further sign change, on an axis fixed in advance. -/
theorem HasRotations.signed (G : HasRotations ρ b P)
    (π : Equiv.Perm ι) (t : ι → Bool) (a : ι) :
    ∃ (k : K) (neg : Bool), P k ∧ ∀ i,
      ρ k (b (π i)) = reflectVector (if i = a then neg else false) (reflectVector (t i) (b i)) := by
  let v := fun i ↦ if t i then (-1 : ℝ) else 1
  let M := Matrix.of fun i j ↦ if π i = j then v i else 0
  have hv (i) : v i * v i = 1 := by unfold v; split <;> simp
  have hM : Mᵀ * M = 1 := signed_orthogonal π v hv
  have hd : M.det * M.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hM
  let d := fun i ↦ if i = a then M.det else (1 : ℝ)
  let N := diagonal d * M
  have hn : Nᵀ * N = 1 := by
    have ht : (diagonal d)ᵀ * diagonal d = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal,
        show (fun i ↦ d i * d i) = fun _ ↦ 1 from funext (fun i ↦ by
          dsimp only [d]; split_ifs <;> simp [hd]), diagonal_one]
    unfold N
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (diagonal d)ᵀ, ht, Matrix.one_mul, hM]
  have hn' : N.det = 1 := by
    simp only [N, det_mul, det_diagonal, d, Finset.prod_ite_eq', Finset.mem_univ, if_true, hd]
  obtain ⟨k, hk, he⟩ := G N hn hn'
  have he' (i) : ρ k (b (π i)) = ((d i * v i : ℝ) : ℂ) • b i := by
    rw [he, Finset.sum_eq_single i]
    · simp [N, Matrix.diagonal_mul, M]
    · intro j _ hj
      simp [N, Matrix.diagonal_mul, M, π.injective.eq_iff, hj]
    simp
  obtain ⟨neg, heq⟩ : ∃ neg : Bool, M.det = if neg then -1 else 1 := by
    rcases sq_eq_one_iff.mp (show M.det ^ 2 = 1 by rw [sq, hd]) with h | h
    · exact ⟨false, h⟩
    exact ⟨true, h⟩
  refine ⟨k, neg, hk, fun i ↦ ?_⟩
  rw [he']
  by_cases hi : i = a <;> cases neg <;> cases ht : t i <;>
    simp only [d, v, heq, ht, reflectVector] <;> simp [hi]

end ClassicalFPP.SectionSix
