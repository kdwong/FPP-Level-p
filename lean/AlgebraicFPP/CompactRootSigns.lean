import AlgebraicFPP.MaximalPairing

/-! The equality of the two chambers at a maximum of the Killing pairing. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate
namespace ClassicalFPP.CartanPair
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "κ" => killingForm ℂ 𝔤

private theorem opposite_vector {T v : 𝔤} (hi : σ T = -T) {a : ℝ}
    (he : ⁅T,v⁆ = (a : ℂ) • v) : ⁅T,σ v⁆ = -(a : ℂ) • σ v := by
  have h := congrArg (complexificationConjugation g) he
  rw [LieHom.map_lie,hi,neg_lie,complexificationConjugation_smul,Complex.conj_ofReal] at h
  rw [neg_smul,← h,neg_neg]

private theorem real_direction {T v : 𝔤} (hi : σ T = -T) {a : ℝ}
    (he : ⁅T,v⁆ = (a : ℂ) • v) :
    ⁅T, v + σ v⁆ = (a : ℂ) • (v - σ v) := by
  change ad ℂ 𝔤 T (v + σ v) = _
  rw [map_add]
  change ⁅T,v⁆ + ⁅T,σ v⁆ = _
  rw [opposite_vector hi he,he,neg_smul,smul_sub,sub_eq_add_neg]

private theorem imaginary_direction {T v : 𝔤} (hi : σ T = -T) {a : ℝ} (ha : a ≠ 0)
    (he : ⁅T,v⁆ = (a : ℂ) • v) (hv : v ≠ 0) : v - σ v ≠ 0 := by
  intro h
  have hh := opposite_vector hi he
  rw [← sub_eq_zero.mp h,he,neg_smul] at hh
  have hz : (a : ℂ) • v = 0 := by
    have h₂ : (2 : ℂ) • ((a : ℂ) • v) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hh
    exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  exact hv ((smul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr ha))

/-- For two imaginary compact elements maximizing their mutual pairing,
the two nonzero real eigenvalues on a common compact eigenvector have
the same sign. -/
theorem MaximalPairing.sign (hP : P.CompactOrbits) {Y J : 𝔤} (hm : P.MaximalPairing Y J)
    (hi : σ Y = -Y) (hj : σ J = -J) {v : 𝔤} (hk : v ∈ P.k) (hv : v ≠ 0)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : ⁅Y,v⁆ = (a : ℂ) • v) (hz : ⁅J,v⁆ = (b : ℂ) • v) :
    0 < a ↔ 0 < b := by
  have hu := P.conjugate_compact hk
  have hq := P.imaginary_positive (P.k.sub_mem hk hu)
    (by rw [map_sub,complexificationConjugation_involutive,neg_sub])
    (imaginary_direction hj hb hz hv)
  have hd : 0 ≤ (κ ⁅v + σ v,Y⁆ ⁅v + σ v,J⁆).re :=
    hm.second hP ⟨_,P.k.add_mem hk hu⟩ (by
      change σ (v + σ v) = v + σ v
      rw [map_add,complexificationConjugation_involutive,add_comm])
  rw [← lie_skew (v + σ v) Y,← lie_skew (v + σ v) J,real_direction hi hy,real_direction hj hz,
    map_neg (κ),LinearMap.neg_apply,map_neg,neg_neg,map_smul (κ),LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul] at hd
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hd
  rw [← mul_assoc] at hd
  have hp : 0 < a * b := lt_of_le_of_ne (nonneg_of_mul_nonneg_left hd hq) (mul_ne_zero ha hb).symm
  rcases mul_pos_iff.mp hp with h | h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false (not_lt.mpr h.1.le) (not_lt.mpr h.2.le)

end ClassicalFPP.CartanPair
