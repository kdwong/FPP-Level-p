import ClassicalFPP.SectionSevenPlaneSpin
import ClassicalFPP.SectionSevenPolytope

/-! The restriction of a compact Frobenius coefficient to the oriented
discrete-series strings. Coordinates are doubled on the compact rows
and integral on the simultaneous rotations. -/

noncomputable section
open scoped Classical
open Module ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {A : Type} [Fintype A] {X V R : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]

/-- A weight in the product of the oriented discrete-series strings. -/
def stringWeight (l : Fin r → ℕ) (a : Fin r → ℤˣ) (n : Fin r → ℕ) (i : Fin r) : ℤ :=
  (a i).val * ((l i : ℤ) + 2 * n i)

theorem string_abs (l : Fin r → ℕ) (a : Fin r → ℤˣ) (n : Fin r → ℕ) (i : Fin r) :
    |stringWeight l a n i| = (l i : ℤ) + 2 * n i := by
  unfold stringWeight
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (l i : ℤ) + 2 * n i by positivity)]
  rcases Int.units_eq_one_or (a i) with h | h <;> simp [h]

/-- The weight decomposition of a finite-dimensional even-row module
with its specified highest weight vector. -/
structure EvenRow (l : Fin r → ℕ) (u : V) where
  space : (Fin r → ℤ) → Submodule ℂ V
  spans : (⨆ w, space w) = ⊤
  diagram : Diagram (highestRow l ∅) (fun w ↦ space w ≠ ⊥)
  highest : space (highestRow l ∅) = ℂ ∙ u
  nonzero : u ≠ 0

variable {l : Fin r → ℕ} {u : V} (U : EvenRow l u)

theorem EvenRow.component (T : V →ₗ[ℂ] R) {v : V} (hv : T v ≠ 0) :
    ∃ (w : Fin r → ℤ) (v : V), v ∈ U.space w ∧ T v ≠ 0 := by
  by_contra! hn
  have h : (⨆ w, U.space w) ≤ T.ker := iSup_le fun w x hx ↦ hn w x hx
  rw [U.spans] at h
  exact hv (h Submodule.mem_top)

variable (F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X) (e : PairedAxes r A)

/-- The doubled odd-row weight operator. -/
def spinWeightOp (θ : ℂ) (i : Fin r) : End ℂ X :=
  (2 * θ) • planeJ F (e (i,false)) (e (i,true))

theorem spinWeightOp_eigen {θ : ℂ} (hθ : θ*θ = -1) {i : Fin r} {a : ℤ}
    (ha : |a| = 1) {x : X} (hx : planeOp F e ((a : ℂ) * θ) i x = 0) :
    spinWeightOp F e θ i x = (a : ℂ) • x := by
  have hm : (a : ℂ) * θ * ((a : ℂ) * θ) = -1 := by
    rw [abs_eq_max_neg] at ha
    rcases (show a = 1 ∨ a = -1 by omega) with rfl | rfl <;> simp [hθ]
  rw [spinWeightOp, LinearMap.smul_apply, planeJ_source F hm hx, smul_smul]
  congr 1
  linear_combination - (a : ℂ) * hθ

/-- Covariance of a single coefficient for simultaneous rotations. -/
def Rotations (θ : ℂ) (b : Fin r → ℤ) (T : V →ₗ[ℂ] X →ₗ[ℂ] R) : Prop :=
  ∀ w, ∀ v ∈ U.space w, ∀ x i,
    (w i : ℂ) • T v x + T v (spinWeightOp F e θ i x) = ((2*b i : ℤ) : ℂ) • T v x

variable {U F e} {θ : ℂ} {b : Fin r → ℤ} {T : V →ₗ[ℂ] X →ₗ[ℂ] R}

theorem Rotations.weight (h : Rotations U F e θ b T) (hθ : θ*θ = -1)
    {w a : Fin r → ℤ} {v : V} {x : X} (hv : v ∈ U.space w) (ha : ∀ i, |a i| = 1)
    (hx : x ∈ polarization F e (fun i ↦ (a i : ℂ)*θ) Finset.univ)
    (hne : T v x ≠ 0) (i : Fin r) : 2*b i = w i + a i := by
  have he := h w v hv x i
  rw [spinWeightOp_eigen F e hθ (ha i) (hx i (Finset.mem_univ i)), map_smul, ← add_smul] at he
  exact_mod_cast (smul_left_injective ℂ hne he).symm

/-- A nonzero coefficient must attain the full signed weight bound.
All discrete-series indices are zero, and only even orientation
parity can occur. -/
theorem Rotations.initial (hθ : θ*θ = -1) (hl : ∀ i, 2 ≤ l i)
    {a : Fin r → ℤˣ} {n : Fin r → ℕ}
    (h : Rotations U F e θ (stringWeight l a n) T)
    {w s : Fin r → ℤ} {v : V} {x : X} (hv : v ∈ U.space w) (hs : ∀ i, |s i| = 1)
    (hx : x ∈ polarization F e (fun i ↦ (s i : ℂ)*θ) Finset.univ)
    (hne : T v x ≠ 0) :
    n = 0 ∧ (∏ i, a i) = 1 ∧ (∀ i, s i = (a i).val) ∧
      ∀ i, w i = (a i).val * highestRow l ∅ i := by
  have hw : U.space w ≠ ⊥ := fun he ↦ hne (by
    have : v = 0 := by rwa [he, Submodule.mem_bot] at hv
    simp [this])
  let B : PairedWeight l ∅ (stringWeight l a n) :=
    ⟨_, U.diagram, w, s, hw, hs, h.weight hθ hv hs hx hne⟩
  obtain ⟨he, hp⟩ := B.saturated hl (fun i ↦ by rw [string_abs]; omega)
  have hn : n = 0 := by
    funext i
    have h₀ := (he i).1
    rw [string_abs] at h₀
    change n i = 0
    omega
  have ha (i : Fin r) : s i = (a i).val := by
    have h₁ : stringWeight l a n i = s i * (l i : ℤ) := (he i).2.1
    simp only [stringWeight, hn, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero] at h₁
    exact mul_right_cancel₀ (show (l i : ℤ) ≠ 0 by have := hl i; omega) h₁.symm
  refine ⟨hn, Units.ext ?_, ha, fun i ↦ ?_⟩
  · change (∏ i, a i).val = 1
    rw [Units.coe_prod]
    exact (Finset.prod_congr rfl fun i _ ↦ (ha i).symm).trans hp
  have heq : w i = s i * (2*(l i : ℤ)-1) := (he i).2.2
  simpa [highestRow, ha] using heq

end ClassicalFPP.SectionSeven
