import SharedGK.Modules.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Nilpotent.Exp

noncomputable section

open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP

local instance (M : Type*) [AddCommGroup M] [Module ℂ M] : Module ℚ M :=
  Module.compHom M (Rat.castHom ℂ)

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V]

private theorem representation_exp_ad_eq_conjugation
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x z : L)
    (hx : IsNilpotent (LieAlgebra.ad ℂ L x)) (hρ : IsNilpotent (ρ x)) :
    ρ (IsNilpotent.exp (LieAlgebra.ad ℂ L x) z) =
      IsNilpotent.exp (ρ x) * ρ z * IsNilpotent.exp (-(ρ x)) := by
  let W := Module.End ℂ V
  let A := LieAlgebra.ad ℂ L x
  let N := ρ x
  let F := LinearMap.mulLeft ℂ N
  let G := LinearMap.mulRight ℂ (-N)
  have hc : Commute F G := LinearMap.commute_mulLeft_right N (-N)
  have hF : IsNilpotent F := by
    obtain ⟨n, hn⟩ := hρ
    change N ^ n = 0 at hn
    exact ⟨n, by simp [F, LinearMap.pow_mulLeft, hn]⟩
  have hG : IsNilpotent G := by
    obtain ⟨n, hn⟩ := hρ.neg
    change (-N) ^ n = 0 at hn
    exact ⟨n, by simp [G, LinearMap.pow_mulRight, hn]⟩
  have hcomm : (F + G).comp ρ.toLinearMap = ρ.toLinearMap.comp A := by
    apply LinearMap.ext
    intro y
    change N * ρ y + ρ y * (-N) = ρ ⁅x, y⁆
    rw [ρ.map_lie, Ring.lie_def, mul_neg, sub_eq_add_neg]
  have he := LinearMap.congr_fun
    (Module.End.commute_exp_left_of_commute hx (hc.isNilpotent_add hF hG) hcomm) z
  change IsNilpotent.exp (F + G) (ρ z) = ρ (IsNilpotent.exp A z) at he
  have heF (w : W) : IsNilpotent.exp F w = IsNilpotent.exp N * w := by
    obtain ⟨n, hn⟩ := hρ
    change N ^ n = 0 at hn
    have hFn : F ^ n = 0 := by simp [F, LinearMap.pow_mulLeft, hn]
    rw [IsNilpotent.exp_eq_sum hFn, IsNilpotent.exp_eq_sum hn]
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
      LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, smul_mul_assoc]
  have heG (w : W) : IsNilpotent.exp G w = w * IsNilpotent.exp (-N) := by
    obtain ⟨n, hn⟩ := hρ.neg
    change (-N) ^ n = 0 at hn
    have hGn : G ^ n = 0 := by simp [G, LinearMap.pow_mulRight, hn]
    rw [IsNilpotent.exp_eq_sum hGn, IsNilpotent.exp_eq_sum hn]
    simp only [G, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.pow_mulRight, LinearMap.mulRight_apply]
    calc
      _ = ∑ i ∈ Finset.range n, w * (((i.factorial : ℚ)⁻¹) • (-N) ^ i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (mul_smul_comm ((i.factorial : ℚ)⁻¹) w ((-N) ^ i)).symm
      _ = _ := (Finset.mul_sum (s := Finset.range n)
        (f := fun i ↦ ((i.factorial : ℚ)⁻¹) • (-N) ^ i) w).symm
  rw [IsNilpotent.exp_add_of_commute hc hF hG, Module.End.mul_apply, heG, heF, ← mul_assoc] at he
  exact he.symm

private theorem exp_apply_eq_quadratic_of_cube_zero
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : Module.End ℂ U) (hA : IsNilpotent A) (v : U)
    (hv : A (A (A v)) = 0) :
    IsNilpotent.exp A v = v + A v + (1 / 2 : ℂ) • A (A v) := by
  have hv' : (A ^ 3) • v = 0 := by
    change (A ^ 3) v = 0
    simpa only [pow_succ, pow_zero, one_mul, Module.End.mul_apply] using hv
  have he := IsNilpotent.exp_smul_eq_sum hv' hA
  change IsNilpotent.exp A v =
    ∑ j ∈ Finset.range 3, ((j.factorial : ℚ)⁻¹ • (A ^ j) v) at he
  rw [he]
  change (∑ j ∈ Finset.range 3, ((((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) • (A ^ j) v)) = _
  norm_num [Finset.sum_range_succ, Module.End.mul_apply, pow_succ]

/-- The three nilpotent exponentials associated with a root triple implement
the Cartan reflection on every finite-dimensional representation on which
the two root vectors act nilpotently. -/
theorem exists_representation_reflection_intertwiner
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) {t e f : L} (ht : IsSl2Triple t e f)
    (he : IsNilpotent (LieAlgebra.ad ℂ L e)) (hf : IsNilpotent (LieAlgebra.ad ℂ L (-f)))
    (heρ : IsNilpotent (ρ e)) (hfρ : IsNilpotent (ρ (-f))) :
    ∃ U : (Module.End ℂ V)ˣ, ∀ (H : L) (a : ℂ),
      ⁅H, e⁆ = a • e → ⁅H, f⁆ = -a • f →
      ρ (H - a • t) * (U : Module.End ℂ V) = (U : Module.End ℂ V) * ρ H := by
  let E := IsNilpotent.exp (LieAlgebra.ad ℂ L e)
  let F := IsNilpotent.exp (LieAlgebra.ad ℂ L (-f))
  let U := (IsNilpotent.isUnit_exp heρ).unit
  let W := (IsNilpotent.isUnit_exp hfρ).unit
  refine ⟨U * W * U, fun H a hHe hHf ↦ ?_⟩
  have hE_H : E H = H - a • e := by
    have h₁ : ⁅e, H⁆ = -(a • e) := by rw [← lie_skew, hHe]
    have h₂ : ⁅e, ⁅e, H⁆⁆ = 0 := by rw [h₁, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
    rw [exp_apply_eq_quadratic_of_cube_zero _ he H (by
      change ⁅e, ⁅e, ⁅e, H⁆⁆⁆ = 0
      rw [h₂, lie_zero])]
    change H + ⁅e, H⁆ + (1 / 2 : ℂ) • ⁅e, ⁅e, H⁆⁆ = _
    simp [h₁, h₂, sub_eq_add_neg]
  have hE_e : E e = e := by
    rw [exp_apply_eq_quadratic_of_cube_zero _ he e (by
      change ⁅e, ⁅e, ⁅e, e⁆⁆⁆ = 0
      simp)]
    change e + ⁅e, e⁆ + (1 / 2 : ℂ) • ⁅e, ⁅e, e⁆⁆ = e
    simp
  have hE_t : E t = t - (2 : ℂ) • e := by
    have h₁ : ⁅e, t⁆ = -((2 : ℂ) • e) := by
      rw [← lie_skew, IsSl2Triple.lie_h_e_smul ℂ ht]
    have h₂ : ⁅e, ⁅e, t⁆⁆ = 0 := by rw [h₁, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
    rw [exp_apply_eq_quadratic_of_cube_zero _ he t (by
      change ⁅e, ⁅e, ⁅e, t⁆⁆⁆ = 0
      rw [h₂, lie_zero])]
    change t + ⁅e, t⁆ + (1 / 2 : ℂ) • ⁅e, ⁅e, t⁆⁆ = _
    simp [h₁, h₂, sub_eq_add_neg]
  have hF_H : F H = H - a • f := by
    have h₁ : ⁅-f, H⁆ = -a • f := by rw [neg_lie, lie_skew, hHf]
    have h₂ : ⁅-f, ⁅-f, H⁆⁆ = 0 := by
      rw [h₁, lie_smul, neg_lie, lie_self, neg_zero, smul_zero]
    rw [exp_apply_eq_quadratic_of_cube_zero _ hf H (by
      change ⁅-f, ⁅-f, ⁅-f, H⁆⁆⁆ = 0
      rw [h₂, lie_zero])]
    change H + ⁅-f, H⁆ + (1 / 2 : ℂ) • ⁅-f, ⁅-f, H⁆⁆ = _
    simp [h₁, h₂, sub_eq_add_neg]
  have hF_e : F e = e + t - f := by
    have h₁ : ⁅-f, e⁆ = t := by rw [neg_lie, lie_skew, ht.lie_e_f]
    have h₂ : ⁅-f, t⁆ = -((2 : ℂ) • f) := by
      rw [neg_lie, lie_skew, IsSl2Triple.lie_lie_smul_f ℂ ht]
    rw [exp_apply_eq_quadratic_of_cube_zero _ hf e (by
      change ⁅-f, ⁅-f, ⁅-f, e⁆⁆⁆ = 0
      rw [h₁, h₂]
      simp)]
    change e + ⁅-f, e⁆ + (1 / 2 : ℂ) • ⁅-f, ⁅-f, e⁆⁆ = _
    rw [h₁, h₂]
    module
  have hreflect : E (F (E H)) = H - a • t := by
    rw [hE_H, map_sub, map_smul, hF_H, hF_e]
    simp only [map_sub, map_add, map_smul, hE_H, hE_e, hE_t]
    module
  have hstep (z : L) :
      ρ (E z) * (U : Module.End ℂ V) = (U : Module.End ℂ V) * ρ z := by
    rw [representation_exp_ad_eq_conjugation ρ e z he heρ]
    change _ * IsNilpotent.exp (ρ e) = _
    rw [mul_assoc, IsNilpotent.exp_neg_mul_exp_self heρ, mul_one]
    exact congrArg (fun a : Module.End ℂ V ↦ a * ρ z) (IsNilpotent.isUnit_exp heρ).unit_spec.symm
  have hstep' (z : L) :
      ρ (F z) * (W : Module.End ℂ V) = (W : Module.End ℂ V) * ρ z := by
    rw [representation_exp_ad_eq_conjugation ρ (-f) z hf hfρ]
    change _ * IsNilpotent.exp (ρ (-f)) = _
    rw [mul_assoc, IsNilpotent.exp_neg_mul_exp_self hfρ, mul_one]
    exact congrArg (fun a : Module.End ℂ V ↦ a * ρ z) (IsNilpotent.isUnit_exp hfρ).unit_spec.symm
  rw [← hreflect]
  change ρ (E (F (E H))) * (↑U * ↑W * ↑U) = (↑U * ↑W * ↑U) * ρ H
  calc
    _ = ((ρ (E (F (E H))) * ↑U) * ↑W) * ↑U := by noncomm_ring
    _ = (↑U * (ρ (F (E H)) * ↑W)) * ↑U := by rw [hstep]; noncomm_ring
    _ = (↑U * ↑W) * (ρ (E H) * ↑U) := by rw [hstep']; noncomm_ring
    _ = _ := by rw [hstep]; noncomm_ring


/-- An eigenvalue of the neutral element in a finite-dimensional root-triple
representation is real. Raising to the last nonzero vector gives a
primitive vector whose neutral eigenvalue is a natural number. -/
theorem imag_eq_zero_of_sl2_neutral_eigenvector
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    [FiniteDimensional ℂ M] {t e f : L} (ht : IsSl2Triple t e f)
    (hn : IsNilpotent (LieModule.toEnd ℂ L M e)) (z : ℂ) (v : M)
    (hv : v ≠ 0) (he : ⁅t, v⁆ = z • v) : z.im = 0 := by
  let E := LieModule.toEnd ℂ L M e
  let u (k : ℕ) := (E ^ k) v
  have hu0 : u 0 ≠ 0 := by simpa [u] using hv
  have hu : ∃ k, u k = 0 := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by change (E ^ k) v = 0; rw [show E ^ k = 0 from hk, LinearMap.zero_apply]⟩
  obtain ⟨k, hk, hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hu0 hu
  have hprim : ht.HasPrimitiveVectorWith (u k) (z + 2 * (k : ℂ)) :=
    ⟨hk, ht.lie_h_pow_toEnd_e he k, by rw [show ⁅e, u k⁆ = u (k + 1) from
      IsSl2Triple.lie_e_pow_toEnd_e k, hk']⟩
  obtain ⟨n, h⟩ := hprim.exists_nat
  have him := congrArg Complex.im h
  have htwo : (2 : ℂ).im = 0 := Complex.natCast_im 2
  simpa only [Complex.add_im, Complex.mul_im, htwo, Complex.natCast_im,
    mul_zero, zero_mul, add_zero] using him

end ClassicalFPP
