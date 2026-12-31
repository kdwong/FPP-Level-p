import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeThreshold
import AlgebraicFPP.PlaneCompactStrings

/-! The two compact rows in an exchange with arbitrary spectators. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : Mat →ₗ⁅ℂ⁆ End ℂ W) {s t : ℂ} {v : W}

variable {F : Type} [AddCommGroup F] [Module ℂ F] (φ : W →ₗ[ℂ] F) {σ u : ℂ}


variable {r m : ℕ} {l : Fin r → ℕ} {i k j : Fin r}
    {x : Fin r → ℝ} {h y b : ℝ} {d φ}

open CompactPlane
variable {Y₀ : Type} [AddCommGroup Y₀] [Module ℂ Y₀]
    {T : Fin r → End ℂ Y₀} {B : Fin r → End ℂ W} {R₀ : Fin r → End ℂ F}
    {p : Y₀ →ₗ[ℂ] W} {a : Fin r → ℤˣ}

/-- In the orientation of the chosen coefficient the two indicated
rotations are those of the exchanged planes. Every other circle
commutes with the compact algebra used in the exchange. -/
structure Circles (B : Fin r → End ℂ W) (d : Mat →ₗ⁅ℂ⁆ End ℂ W)
    (a : Fin r → ℤˣ) (i k : Fin r) : Prop where
  first : B i = ((a i).val:ℂ) • d h₁
  second : B k = ((a k).val:ℂ) • d h₂
  away : ∀ n, n ≠ i → n ≠ k →
    Function.Commute (B n) (d X) ∧ Function.Commute (B n) (d U)

/-- The compact image in the induction for these two planes. -/
structure CompactMap (T : Fin r → End ℂ Y₀) (B : Fin r → End ℂ W)
    (d : Mat →ₗ⁅ℂ⁆ End ℂ W) (p : Y₀ →ₗ[ℂ] W) : Prop where
  rotations : ∀ i v, B i (p v) = p (T i v)
  first : ∀ w ∈ LinearMap.range p, d X w ∈ LinearMap.range p
  second : ∀ w ∈ LinearMap.range p, d U w ∈ LinearMap.range p

theorem unturn {H A : End ℂ W} {n : ℕ} (ε : ℤˣ)
    (h : H = (ε.val : ℂ) • A)
    (hw : H v = (↑(ε.val*(n:ℤ)):ℂ) • v) :
    A v = (n:ℂ) • v := by
  rw [h,LinearMap.smul_apply,Int.cast_mul,Int.cast_natCast,mul_smul] at hw
  have hne : (ε.val:ℂ) ≠ 0 := by exact_mod_cast ε.ne_zero
  exact (smul_right_injective W hne) hw

theorem rotate (a : ℤˣ) (t : ℤ) : |a.val * t| = |t| := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp

variable (D : Circles B d a i k) (H : CompactMap T B d p) (W₀ : WeightSpan l j T)
    (hd : i ≠ k) (hl : ∀ n, 2 ≤ l n)

include D H W₀ hd hl in
theorem Circles.bound {s t : ℤ}
    (hw : v ∈ LinearMap.range p) (hv : v ≠ 0) (hz : Wt d s t v)
    (hs : ∀ n, n ≠ i → n ≠ k → B n v = (stringWeight l a 0 n:ℂ) • v) :
    Bound l j i k s t := by
  let z : Fin r → ℤ := fun n ↦ if n = i then (a i).val*s else
    if n = k then (a k).val*t else stringWeight l a 0 n
  have he (n) : B n v = (z n:ℂ) • v := by
    dsimp only [z]
    split
    · next hi =>
        subst n
        rw [D.first,LinearMap.smul_apply,hz.left,Int.cast_mul,mul_smul]
    next hi =>
      split
      · next hk =>
          subst n
          rw [D.second,LinearMap.smul_apply,hz.right,Int.cast_mul,mul_smul]
      next hk => exact hs n hi hk
  have hu := (W₀.range H.rotations z hw hv he).some.polytope hl
  refine ⟨z,hu,by simpa only [z,if_pos rfl] using rotate (a i) s,
    by simpa only [z,if_neg hd.symm,if_pos rfl,if_true] using rotate (a k) t,?_⟩
  intro n hi hk
  simp [z,hi,hk,string_abs]

include D H W₀ hd hl in
theorem Circles.trial
    (hw : v ∈ LinearMap.range p)
    (hv : ∀ n, B n v = (stringWeight l a 0 n:ℂ) • v) :
    Trial l j i k d v := by
  let S : Submodule ℂ W :=
    { carrier := {w | w ∈ LinearMap.range p ∧
        ∀ n, n ≠ i → n ≠ k → B n w = (stringWeight l a 0 n:ℂ) • w}
      zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
      add_mem' := fun {x y} hx hy ↦ ⟨Submodule.add_mem _ hx.1 hy.1,
        fun n h₁ h₂ ↦ by rw [map_add,hx.2 n h₁ h₂,hy.2 n h₁ h₂,smul_add]⟩
      smul_mem' := fun c x hx ↦ ⟨Submodule.smul_mem _ c hx.1,
        fun n h₁ h₂ ↦ by rw [map_smul,hx.2 n h₁ h₂,smul_comm]⟩ }
  refine ⟨⟨unturn _ D.first ?_,unturn _ D.second ?_⟩,S,⟨hw,fun n _ _ ↦ hv n⟩,
    fun w e ↦ ⟨H.first w e.1,?_⟩,fun w e ↦ ⟨H.second w e.1,?_⟩,
    fun s t w e hwt hn ↦ D.bound H W₀ hd hl e.1 hn hwt e.2⟩
  · simpa [stringWeight] using hv i
  · simpa [stringWeight] using hv k
  · intro n hi hk
    rw [(D.away n hi hk).1 w,e.2 n hi hk,map_smul]
  · intro n hi hk
    rw [(D.away n hi hk).2 w,e.2 n hi hk,map_smul]

#print axioms Circles.trial
end ClassicalFPP.SectionSeven.PlaneExchange
