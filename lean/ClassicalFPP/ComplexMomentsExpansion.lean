import ClassicalFPP.ComplexMomentsBound

/-! Finite rational expansion in the two exponents. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

variable {a : ℝ} {x y : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {P T : Module.End ℂ V} {u : ℕ → ℕ → V}

/-- Rational continuation for a family with values in a finite-dimensional
space. Each term of the expansion is regular if both exponents avoid
the poles of the corresponding rising factorials. -/
theorem finite_value [FiniteDimensional ℂ V] (ha : 0 ≤ a)
    (hx : Regular (a+1) x) (hy : Regular (a+1) y) (hu : Recurs a P T u) :
    ∃ v : V, ∀ f : Module.Dual ℂ V, Value x y (fun i j ↦ f (u i j)) (f v) := by
  obtain ⟨N,hN⟩ := degree_bound ha P T
  let A (k l : ℕ) := ∀ w, Recurs a P T w →
    (∀ i j, i+j < k ∨ i+j = k ∧ i < l → w i j = 0) →
    ∃ v : V, ∀ f : Module.Dual ℂ V, Value x y (fun i j ↦ f (w i j)) (f v)
  have hb : A N 0 := by
    intro w hw hz
    have he := hN w hw (fun i j h ↦ hz i j (.inl h))
    refine ⟨0,fun f ↦ ?_⟩
    rw [map_zero]
    exact (Value.const x y 0).congr fun i j ↦ by rw [he,map_zero]
  have step (k l : ℕ) (hl : l ≤ k) (ih : A k (l+1)) : A k l := by
    intro w hw hz
    let n := k-l
    have hn : l+n = k := by omega
    have h₀ (i j : ℕ) (h : i+j < l+n) : w i j = 0 := hz i j (.inl (h.trans_eq hn))
    let c := (quotient a n l l n)⁻¹ • w l n
    let b (i j : ℕ) := w i j - quotient a n l i j • c
    have h₁ (i j : ℕ) (h : i+j < k ∨ i+j = k ∧ i < l+1) : b i j = 0 := by
      by_cases he : i = l ∧ j = n
      · rcases he with ⟨hi,hj⟩
        subst i
        subst j
        unfold b c
        rw [smul_inv_smul₀ (quotient_diag ha n l),sub_self]
      have hq : j < n ∨ i < l := by omega
      unfold b
      rw [hz i j (by omega),quotient_zero hq,zero_smul,sub_zero]
    obtain ⟨v,hv⟩ := ih b (hw.remove ha l n h₀) h₁
    refine ⟨v + quotient a n l x y • c,fun f ↦ ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    apply ((hv f).add ((quotient_value ha hx hy n l).mul (Value.const x y (f c)))).congr
    intro i j
    unfold b
    rw [map_sub,map_smul,smul_eq_mul,sub_add_cancel]
  have line (k : ℕ) (ih : A (k+1) 0) : A k 0 := by
    have hend : A k (k+1) :=
      fun w hw hz ↦ ih w hw fun i j h ↦ hz i j (by omega)
    exact Nat.decreasingInduction' (P := A k)
      (fun l _ hl ↦ step k l (by omega)) (Nat.zero_le (k+1)) hend
  have h0 : A 0 0 := Nat.decreasingInduction' (P := fun k ↦ A k 0)
    (fun k _ _ ↦ line k) (Nat.zero_le N) hb
  exact h0 u hu (fun i j h ↦ by omega)

end ClassicalFPP.ComplexMoments
