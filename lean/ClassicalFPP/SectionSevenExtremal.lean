import ClassicalFPP.SectionSevenEigenvectors
import ClassicalFPP.SectionSevenFibres
import ClassicalFPP.SectionSevenCoupling

/-! The initial oriented coefficient on the contragredient compact
type is a pure tensor. This assertion is needed before the odd
Clifford contraction in the exceptional case. -/

noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {A : Type} [Fintype A] {X V : Type}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
    {l : Fin r → ℕ} {u : V} (U : EvenRow l u)
    (F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X) (e : PairedAxes r A) (θ : ℂ)

def EvenRow.tensors : Set (V ⊗[ℂ] X) :=
  {z | ∃ (v : V) (x : X) (w a : Fin r → ℤ), z = v ⊗ₜ[ℂ] x ∧ v ∈ U.space w ∧
    (∀ i, |a i| = 1) ∧ x ∈ polarization F e (fun i ↦ (a i : ℂ)*θ) Finset.univ}

theorem EvenRow.tensors_span (hθ : θ*θ = -1) :
    Submodule.span ℂ (U.tensors F e θ) = ⊤ := by
  let N := Submodule.span ℂ (U.tensors F e θ)
  suffices h : ∀ v : V, ∀ x : X, v ⊗ₜ[ℂ] x ∈ N by
    refine top_unique fun z hz ↦ ?_
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact N.zero_mem
    | add x y hx hy => exact N.add_mem hx hy
    | tmul v x => exact h v x
  intro v x
  by_contra hz
  let T := TensorProduct.curry N.mkQ
  have hn : T v ≠ 0 := by
    intro he
    apply hz
    rw [← N.ker_mkQ]
    exact LinearMap.congr_fun he x
  obtain ⟨w, v, hv, hn⟩ := U.component T hn
  obtain ⟨x, hx⟩ : ∃ x, T v x ≠ 0 :=
    Classical.byContradiction fun h ↦ hn (LinearMap.ext (not_exists_not.mp h))
  obtain ⟨a, s, ha, hs, hne⟩ := polarization.component F e θ hθ _ hx Finset.univ
  have he : v ⊗ₜ[ℂ] s ∈ N := Submodule.subset_span ⟨v,s,w,a,rfl,hv,ha,hs⟩
  exact hne (show v ⊗ₜ[ℂ] s ∈ N.mkQ.ker by rwa [N.ker_mkQ])

/-- On the simultaneous weight (l₁,…,lᵣ), every vector belongs to
the tensor product of the even highest line and the specified
positive paired weight space on the odd row. -/
theorem EvenRow.extremal (hθ : θ*θ = -1) (hl : ∀ i, 2 ≤ l i)
    (H : Fin r → End ℂ V) (hH : ∀ w, ∀ v ∈ U.space w, ∀ i, H i v = (w i : ℂ) • v)
    (z : V ⊗[ℂ] X) (hz : ∀ i, diagonal (H i) (spinWeightOp F e θ i) z =
      ((2*(l i : ℤ) : ℤ) : ℂ) • z) :
    ∃ s ∈ polarization F e (fun _ ↦ θ) Finset.univ, u ⊗ₜ[ℂ] s = z := by
  let W := (polarization F e (fun _ ↦ θ) Finset.univ).map (TensorProduct.mk ℂ V X u)
  let D := fun i ↦ diagonal (H i) (spinWeightOp F e θ i)
  have he {w a : Fin r → ℤ} {v : V} {x : X} (hv : v ∈ U.space w)
      (ha : ∀ i, |a i| = 1) (hx : x ∈ polarization F e (fun i ↦ (a i : ℂ)*θ) Finset.univ)
      (i) : D i (v ⊗ₜ[ℂ] x) = ((w i + a i : ℤ) : ℂ) • (v ⊗ₜ[ℂ] x) := by
    unfold D
    rw [diagonal_apply, hH w v hv,
      spinWeightOp_eigen F e hθ (ha i) (hx i (Finset.mem_univ _)),
      Int.cast_add, add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  change z ∈ W
  refine simultaneous_weight (S := U.tensors F e θ) D ?_ _ W ?_
    (by rw [U.tensors_span F e θ hθ]; exact Submodule.mem_top) hz
  · rintro _ ⟨v,x,w,a,rfl,hv,ha,hx⟩ i
    exact ⟨_, he hv ha hx i⟩
  rintro _ ⟨v,x,w,a,rfl,hv,ha,hx⟩ h
  by_cases hn : v ⊗ₜ[ℂ] x = 0
  · rw [hn]
    exact W.zero_mem
  have hw : U.space w ≠ ⊥ := by
    intro hy
    rw [hy, Submodule.mem_bot] at hv
    exact hn (by rw [hv, TensorProduct.zero_tmul])
  have ht (i) : 2 * (l i : ℤ) = w i + a i := by
    exact_mod_cast smul_left_injective ℂ hn ((h i).symm.trans (he hv ha hx i))
  let B : PairedWeight l ∅ (fun i ↦ l i) := ⟨_,U.diagram,w,a,hw,ha,ht⟩
  obtain ⟨bound, _⟩ := B.saturated hl (fun i ↦ by simp)
  have ha' (i) : a i = 1 := by
    have hi : (l i : ℤ) = a i * (l i : ℤ) := (bound i).2.1
    exact mul_right_cancel₀ (show (l i : ℤ) ≠ 0 by have := hl i; omega)
      (hi.symm.trans (one_mul _).symm)
  have hw' : w = highestRow l ∅ := funext fun i ↦ by
    have hi : w i = a i * (2*(l i : ℤ)-1) := (bound i).2.2
    simpa [ha', highestRow] using hi
  rw [hw', U.highest] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨c • x, Submodule.smul_mem _ _ (by simpa [ha'] using hx), ?_⟩
  rw [TensorProduct.mk_apply, TensorProduct.smul_tmul]

end ClassicalFPP.SectionSeven
