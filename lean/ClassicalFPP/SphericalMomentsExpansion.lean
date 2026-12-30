import ClassicalFPP.SphericalMomentsEigen

/-! Rational continuation in a finite-dimensional space of coefficients. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {d : ℝ} {x : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Module.End ℂ V} {u : ℕ → V}

theorem Recurrence.subtract (hu : Recurrence d D u) (hd : 0 < d)
    {k : ℕ} {v : V} (hv : D v = eigen d k • v) :
    Recurrence d D (fun m ↦ u m - ratio d k m • v) := by
  intro m
  rw [map_sub,map_smul,hv,hu m]
  conv_rhs => rw [sub_sub_sub_comm,← sub_smul,smul_sub,smul_smul]
  rw [smul_smul,mul_comm (ratio d k _),ratio_recurrence hd]

/-- Successively subtract the factorial quotients. Since each first
nonzero term must be an eigenvector, finitely many steps suffice. -/
theorem finite_continuation [FiniteDimensional ℂ V] (hd : 0 < d) (hx : Regular d x)
    (hu : Recurrence d D u) :
    ∃ y : V, ∀ f : Module.Dual ℂ V, HasValue x (fun m ↦ f (u m)) (f y) := by
  obtain ⟨N,hN⟩ := finite_bound hd D
  let P (k : ℕ) := ∀ a : ℕ → V, Recurrence d D a → (∀ j < k, a j = 0) →
    ∃ y : V, ∀ f : Module.Dual ℂ V, HasValue x (fun m ↦ f (a m)) (f y)
  have hb : P N := by
    intro a ha hz
    refine ⟨0,fun f ↦ ?_⟩
    simpa only [hN a ha hz,map_zero] using HasValue.const x 0
  have step (k : ℕ) (ih : P (k+1)) : P k := by
    intro a ha hz
    let c := (ratio d k k)⁻¹ • a k
    have hc : D c = eigen d k • c := by
      unfold c
      rw [map_smul,ha.at_first hz,smul_comm]
    let b (m : ℕ) := a m - ratio d k m • c
    have hb' : ∀ j < k+1, b j = 0 := by
      intro j hj
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|h
      · unfold b c
        rw [smul_inv_smul₀ (ratio_diagonal hd _),sub_self]
      · unfold b
        rw [hz j h,ratio_zero h,zero_smul,sub_zero]
    obtain ⟨y,hy⟩ := ih b (ha.subtract hd hc) hb'
    refine ⟨y + ratio d k x • c,fun f ↦ ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    apply ((hy f).add ((ratio_value hd hx k).mul (HasValue.const x (f c)))).congr
    intro m
    unfold b
    rw [map_sub,map_smul,smul_eq_mul,sub_add_cancel]
  have h0 : P 0 := Nat.decreasingInduction' (P := P)
    (fun k _ _ ↦ step k) (Nat.zero_le N) hb
  exact h0 u hu (fun j hj ↦ (Nat.not_lt_zero j hj).elim)

end ClassicalFPP.SphericalMoments
