import AlgebraicFPP.CompactCartanRoots
import Mathlib.Tactic.Linarith

/-! Imaginary representatives of the chambers of the compact root system. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 610000

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g}

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "κ" => killingForm ℂ 𝔤

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem CartanPair.conjugate_compact (P : CartanPair K g) {x : 𝔤} (hx : x ∈ P.k) :
    σ x ∈ P.k := by
  obtain ⟨v, rfl⟩ := hx
  let j := complexificationLieHom P.kReal.incl
  change σ (j v) ∈ P.k
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    refine ⟨conj c ⊗ₜ[ℝ] y, ?_⟩
    exact (complexificationConjugation_tmul g c (y : g)).symm
  | add x y h₁ h₂ => rw [map_add, map_add]; exact P.k.add_mem h₁ h₂

/-- The Killing form is negative definite on the compact real form. -/
theorem CartanPair.real_negative (P : CartanPair K g) {x : 𝔤} (hx : x ∈ P.k)
    (hr : σ x = x) (hne : x ≠ 0) : (κ x x).re < 0 := by
  have h := P.cartanHermitianForm_positive x hne
  rw [P.cartanHermitianForm_compact x ⟨x,hx⟩,hr,Complex.neg_re] at h
  exact neg_pos.mp h

/-- The Killing form is positive definite on the imaginary compact subspace. -/
theorem CartanPair.imaginary_positive (P : CartanPair K g) {x : 𝔤} (hx : x ∈ P.k)
    (hi : σ x = -x) (hne : x ≠ 0) : 0 < (κ x x).re := by
  have h := P.cartanHermitianForm_positive x hne
  rw [P.cartanHermitianForm_compact x ⟨x,hx⟩,hi,map_neg,LinearMap.neg_apply,neg_neg] at h
  exact h

namespace CompactWeightData
variable (D : CompactWeightData P)

/-- Imaginary projection of a compact Cartan element. Each root takes
twice the real part of its former value. -/
theorem imaginary_projection (hD : D.HasKillingNorm) (T : D.h) :
    ∃ H : D.h, σ H.val.val = -H.val.val ∧
      ∀ a : D.h.root, (a.val H).re = 2 * (a.val T).re := by
  obtain ⟨J,hJ⟩ := hD.1 T
  have he : σ J.val.val = T.val.val := by rw [hJ,complexificationConjugation_involutive]
  have h₁ : σ (T-J : D.h).val.val = -(T-J : D.h).val.val := by
    change σ (T.val.val-J.val.val) = -(T.val.val-J.val.val)
    rw [map_sub,he,← hJ,neg_sub]
  have h₂ : σ (Complex.I • (T+J) : D.h).val.val = -(Complex.I • (T+J) : D.h).val.val := by
    change σ (Complex.I • (T.val.val+J.val.val)) = -(Complex.I • (T.val.val+J.val.val))
    rw [complexificationConjugation_smul,map_add,he,← hJ,add_comm J.val.val,Complex.conj_I,neg_smul]
  have val (a : D.h.root) : (a.val (T-J)).re = 2 * (a.val T).re := by
    have h := Complex.conj_eq_iff_im.mp (D.imaginary_root_real a h₂)
    let f := a.val.toLinear
    change (f (Complex.I • (T+J))).im = 0 at h
    change (f (T-J)).re = 2 * (f T).re
    simp only [map_smul,map_add,smul_eq_mul,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_add,Complex.add_re] at h
    rw [map_sub,Complex.sub_re]
    linarith
  exact ⟨T-J,h₁,val⟩

/-- There is an imaginary element of the real compact Cartan with exactly
the prescribed signs. The equality fixes a common normalization. -/
theorem chamber (hD : D.HasKillingNorm) :
    ∃ H : D.h, σ H.val.val = -H.val.val ∧
    (∀ a : D.h.root, a.val H ≠ 0) ∧
    (∀ a : D.h.root, (a.val H).re = 2 * (a.val D.positiveElement).re) := by
  obtain ⟨H,hH,val⟩ := D.imaginary_projection hD D.positiveElement
  refine ⟨H,hH,fun a ha ↦ ?_,val⟩
  have e := val a
  rw [ha,Complex.zero_re] at e
  exact D.regular a ((mul_eq_zero.mp e.symm).resolve_left (by norm_num))

end CompactWeightData
end ClassicalFPP
