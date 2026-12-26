import ClassicalFPP.SplitSymplecticEndUnipotent

noncomputable section

open Matrix
open scoped Matrix

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I] (i : I)

local notation "V" => I ⊕ I → ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ

private theorem symplectic_inverse_pair (g : symplecticGroup I ℂ) :
    J I ℂ * (↑g⁻¹ : M) = (g : M).transpose * J I ℂ := by
  have hi : (g : M) * (↑g⁻¹ : M) = 1 :=
    congrArg (fun h : symplecticGroup I ℂ => (h : M)) (mul_inv_cancel g)
  calc
    _ = ((g : M).transpose * J I ℂ * (g : M)) * (↑g⁻¹ : M) := by
      rw [SymplecticGroup.mem_iff'.mp g.property]
    _ = _ := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]

/-- Conjugation acts on the parameter by the defining action tensored with the active line. -/
theorem endNilpotentLinear_conjugate (g : symplecticGroup I ℂ) (c : ℂ)
    (hl : (g : M) *ᵥ endLine i = c • endLine i) (u : V) :
    (g : M) * endNilpotentLinear i u * (↑g⁻¹ : M) =
      c • endNilpotentLinear i ((g : M) *ᵥ u) := by
  let S := vecMulVec u (endLine i) + vecMulVec (endLine i) u
  change (g : M) * (S * J I ℂ) * (↑g⁻¹ : M) = _
  calc
    _ = ((g : M) * S) * (J I ℂ * (↑g⁻¹ : M)) := by noncomm_ring
    _ = ((g : M) * S * (g : M).transpose) * J I ℂ := by
      rw [symplectic_inverse_pair]
      noncomm_ring
    _ = _ := by
      simp only [S, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul,
        vecMul_transpose, hl, smul_vecMulVec, vecMulVec_smul, ← smul_add, smul_mul_assoc]
      simp [endNilpotentLinear, Matrix.add_mul, vecMulVec_mul]

theorem endGroup_perpFunctional_character (g : symplecticGroup I ℂ) (c : ℂˣ)
    (hl : (g : M) *ᵥ endLine i = (c : ℂ) • endLine i) (v : V) :
    endPerpFunctional i ((g : M) *ᵥ v) = (↑c⁻¹ : ℂ) * endPerpFunctional i v := by
  have ht : (c : ℂ) • ((g : M).transpose *ᵥ (J I ℂ *ᵥ endLine i)) = J I ℂ *ᵥ endLine i := by
    have h := congrArg (fun a : M => a *ᵥ endLine i) (SymplecticGroup.mem_iff'.mp g.property)
    simpa only [← Matrix.mulVec_mulVec, hl, Matrix.mulVec_smul] using h
  have ht' : (g : M).transpose *ᵥ (J I ℂ *ᵥ endLine i) =
      (↑c⁻¹ : ℂ) • (J I ℂ *ᵥ endLine i) := by
    simpa only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      using congrArg (fun w : V => (↑c⁻¹ : ℂ) • w) ht
  change ((g : M) *ᵥ v) (.inr i) - ((g : M) *ᵥ v) (.inl i) =
    (↑c⁻¹ : ℂ) * (v (.inr i) - v (.inl i))
  rw [← endLine_symplectic_pair, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    ht', dotProduct_smul, endLine_symplectic_pair]
  rfl

theorem endUnipotentSubgroup_conjugate (g h : symplecticGroup I ℂ) (c : ℂˣ)
    (hl : (g : M) *ᵥ endLine i = (c : ℂ) • endLine i)
    (hh : h ∈ endUnipotentSubgroup i) : g * h * g⁻¹ ∈ endUnipotentSubgroup i := by
  change (h : M) - 1 ∈ endNilpotentSpace i at hh
  obtain ⟨u, hu⟩ := hh
  change endNilpotentLinear i u.val = (h : M) - 1 at hu
  have hgu : (g : M) *ᵥ u.val ∈ endPerp i := by
    change endPerpFunctional i ((g : M) *ᵥ u.val) = 0
    have hz : endPerpFunctional i u.val = 0 := u.property
    rw [endGroup_perpFunctional_character i g c hl, hz, mul_zero]
  have hi : (g : M) * (↑g⁻¹ : M) = 1 :=
    congrArg (fun k : symplecticGroup I ℂ => (k : M)) (mul_inv_cancel g)
  change (g : M) * (h : M) * (↑g⁻¹ : M) - 1 ∈ endNilpotentSpace i
  have he : (g : M) * (h : M) * (↑g⁻¹ : M) - 1 =
      (g : M) * ((h : M) - 1) * (↑g⁻¹ : M) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hi]
  rw [he, ← hu, endNilpotentLinear_conjugate i g (c : ℂ) hl]
  exact (endNilpotentSpace i).smul_mem _ ⟨⟨(g : M) *ᵥ u.val, hgu⟩, rfl⟩

end ClassicalFPP.SplitSymplecticEnd
