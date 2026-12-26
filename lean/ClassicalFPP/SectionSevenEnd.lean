import ClassicalFPP.SectionSevenSpinors
import ClassicalFPP.SectionSevenEndMatrices

/-! Lemma 7.4 at the two-plane end. The trace-free part of the
discrete-series action is arbitrary. Its contribution cancels in
the Clifford contraction. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ClassicalFPP.SectionSeven

variable {I : Type} [Fintype I] {X : Type*} [AddCommGroup X] [Module ℂ X]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
    (i j : I) (θ : ℂ) (D : Mat₂ →ₗ[ℂ] Module.End ℂ X)

/-- The compact contribution on a source of even weight q. -/
def pairedRotation (q : ℂ) : Module.End ℂ X :=
  (-θ / 2 * (θ * q)) • (1 : Module.End ℂ X) + (θ / 2) • planeJ F i j

/-- Evaluation in the compact picture, on the two paired axes. Here D
is the differential of the trace-free part of the split Levi action,
followed by evaluation. -/
def pairedAction (q x : ℂ) (n : ℕ) (f : Two → ℂ) : Module.End ℂ X :=
  let A := symmetricPart (pairedBlock θ f)
  (f 0 - θ * f 1) • pairedRotation F i j θ q +
    (x * A.trace + endDensity n A) • (1 : Module.End ℂ X) + D (traceFree A)

/-- The remaining terms of the differential are the compact rotations
from the plane into the n residual axes. -/
def endAction (k : ℕ) (x : ℂ) (R : Finset I) (s : X) : X :=
  pairedAction F i j θ D (k - 1 / 2) x R.card ![1, 0] (coordinate F i s) +
  pairedAction F i j θ D (k - 1 / 2) x R.card ![0, 1] (coordinate F j s) +
    ∑ r ∈ R, (1 / 2 : ℂ) • isotropic F i j (-θ) (coordinate F r (coordinate F r s))

variable {i j θ} {s : X} (hij : i ≠ j) (hθ : θ * θ = -1)
  (hz : isotropic F i j θ s = 0)

include hij hθ in
theorem pairedRotation_eq (q : ℂ) (s : X) :
    pairedRotation F i j θ q (isotropic F i j (-θ) s) =
      (q / 2 - 1 / 4) • isotropic F i j (-θ) s := by
  have h₁ : -θ / 2 * (θ * q) = q / 2 := by linear_combination -q / 2 * hθ
  have h₂ : θ / 2 * (θ / 2) = -1 / 4 := by linear_combination hθ / 4
  simp only [pairedRotation, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    planeJ_target F hij hθ s, smul_smul, h₁, h₂]
  module

include hij hθ hz in
theorem pairedAction_sum {n b : ℕ} (hn : n + 1 = 2 * b) (q x : ℂ) :
    pairedAction F i j θ D q x n ![1, 0] (coordinate F i s) +
    pairedAction F i j θ D q x n ![0, 1] (coordinate F j s) =
      (q / 2 - 1 / 4 + (x + b)) • isotropic F i j (-θ) s := by
  let Z := pairedRotation F i j θ q + (x + b) • (1 : Module.End ℂ X)
  let T := fun f ↦ traceFree (symmetricPart (pairedBlock θ f))
  have eq (f : Two → ℂ) : pairedAction F i j θ D q x n f =
      (f 0 - θ * f 1) • Z + D (T f) := by
    dsimp only [pairedAction, Z, T]
    rw [endDensity_eq hn, (paired_rotations hθ f).2]
    module
  have hc : coordinate F j s = θ • coordinate F i s := by
    have hh := congrArg (fun u : X ↦ θ • u) hz
    simp only [isotropic, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
      smul_smul, hθ, neg_smul, one_smul, smul_zero] at hh
    exact (sub_eq_zero.mp (show θ • coordinate F i s - coordinate F j s = 0 by
      rwa [sub_eq_add_neg])).symm
  have cancel : D (T ![1, 0]) (coordinate F i s) + D (T ![0, 1]) (coordinate F j s) = 0 := by
    have hh := congrArg (fun A ↦ D A (coordinate F i s)) (paired_traceFree hθ)
    rw [hc, map_smul]
    simpa only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply] using hh
  rw [eq, eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, mul_one,
    zero_sub, one_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [add_add_add_comm, cancel, add_zero, ← map_smul, ← map_add]
  change Z (isotropic F i j (-θ) s) = _
  simp only [Z, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    pairedRotation_eq F hij hθ]
  simp only [add_smul]

include hij hθ hz in
/-- The end constant is k/2. Both orientations give the same identity. -/
theorem endAction_eq {b : ℕ} (k : ℕ) (x : ℂ) (R : Finset I) (hR : R.card + 1 = 2 * b) :
    endAction F i j θ D k x R s = (x + k / 2) • isotropic F i j (-θ) s := by
  have he : (R.card : ℂ) + 1 = 2 * b := by exact_mod_cast hR
  have hc : ((k : ℂ) - 1 / 2) / 2 - 1 / 4 + (x + b) + R.card * (-(1 / 2 : ℂ)) =
      x + k / 2 := by linear_combination -he / 2
  rw [endAction, pairedAction_sum F D hij hθ hz hR]
  simp only [coordinate_square_apply, map_neg, smul_neg, Finset.sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← neg_smul, ← mul_neg, ← add_smul, hc]

include hij hθ hz in
theorem endAction_ne {b : ℕ} {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x)
    (R : Finset I) (hR : R.card + 1 = 2 * b) (hs : s ≠ 0) :
    endAction F i j θ D k x R s ≠ 0 := by
  rw [endAction_eq F D hij hθ hz k x R hR]
  refine smul_ne_zero ?_ (isotropic_ne F hs hz)
  simpa using Complex.ofReal_ne_zero.mpr (show x + (k : ℝ) / 2 ≠ 0 by
    have : 0 < k := by omega
    positivity)

end ClassicalFPP.SectionSeven
