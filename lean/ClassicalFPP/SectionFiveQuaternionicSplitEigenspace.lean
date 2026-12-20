import ClassicalFPP.SectionFiveQuaternionicSplitMatrixAction
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The actual two-dimensional defining eigenspace on each regular quaternionic split line. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private theorem paired_eigen_zero {a b x y : ℂ} (hs : a * a ≠ b * b)
    (h₁ : a * y = b * x) (h₂ : a * x = b * y) : x = 0 ∧ y = 0 := by
  have hx : (a * a - b * b) * x = 0 := by
    calc
      _ = a * (a * x) - b * (b * x) := by ring
      _ = a * (b * y) - b * (a * y) := by rw [h₂, ← h₁]
      _ = 0 := by ring
  have hy : (a * a - b * b) * y = 0 := by
    calc
      _ = a * (a * y) - b * (b * y) := by ring
      _ = a * (b * x) - b * (a * x) := by rw [h₁, ← h₂]
      _ = 0 := by ring
  exact ⟨(mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hs),
    (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hs)⟩

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "H" => (quaternionicResidualSplitElement s m d).val.val

/-- When the squared split parameters are distinct, each nonzero split
eigenvalue has exactly the two prescribed complex coordinates. -/
theorem quaternionicResidualSplit_eigenvector_eq (i : Fin s) (hi : d i ≠ 0)
    (hreg : Function.Injective (fun j ↦ d j ^ 2)) (v : Idx → ℂ)
    (hv : (H).mulVec v = (d i : ℂ) • v) :
    v = quaternionicResidualSplitVector s m i
      (v (.inl (.inl (i.castAdd m))), v (.inr (.inl (i.castAdd m)))) := by
  have hdi : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
  have hup (j : Fin s) : (d j : ℂ) * v (.inl (.inr j)) =
      (d i : ℂ) * v (.inl (.inl (j.castAdd m))) := by
    simpa only [quaternionicResidualSplitMatrix_upper_positive, Pi.smul_apply, smul_eq_mul] using
      congrFun hv (.inl (.inl (j.castAdd m)))
  have hun (j : Fin s) : (d j : ℂ) * v (.inl (.inl (j.castAdd m))) =
      (d i : ℂ) * v (.inl (.inr j)) := by
    simpa only [quaternionicResidualSplitMatrix_upper_negative, Pi.smul_apply, smul_eq_mul] using
      congrFun hv (.inl (.inr j))
  have hlp (j : Fin s) : -(d j : ℂ) * v (.inr (.inr j)) =
      (d i : ℂ) * v (.inr (.inl (j.castAdd m))) := by
    simpa only [quaternionicResidualSplitMatrix_lower_positive, Pi.smul_apply, smul_eq_mul] using
      congrFun hv (.inr (.inl (j.castAdd m)))
  have hln (j : Fin s) : -(d j : ℂ) * v (.inr (.inl (j.castAdd m))) =
      (d i : ℂ) * v (.inr (.inr j)) := by
    simpa only [quaternionicResidualSplitMatrix_lower_negative, Pi.smul_apply, smul_eq_mul] using
      congrFun hv (.inr (.inr j))
  have hs (j : Fin s) (hj : j ≠ i) : (d j : ℂ) * (d j : ℂ) ≠ (d i : ℂ) * (d i : ℂ) := by
    intro he
    have he' : d j * d j = d i * d i := by exact_mod_cast he
    exact hj (hreg (by simpa only [pow_two] using he'))
  have hu0 (j : Fin s) (hj : j ≠ i) :
      v (.inl (.inl (j.castAdd m))) = 0 ∧ v (.inl (.inr j)) = 0 :=
    paired_eigen_zero (hs j hj) (hup j) (hun j)
  have hl0 (j : Fin s) (hj : j ≠ i) :
      v (.inr (.inl (j.castAdd m))) = 0 ∧ v (.inr (.inr j)) = 0 :=
    paired_eigen_zero (by simpa only [neg_mul_neg] using hs j hj) (hlp j) (hln j)
  have hui : v (.inl (.inr i)) = v (.inl (.inl (i.castAdd m))) :=
    mul_left_cancel₀ hdi (hup i)
  have hli : v (.inr (.inr i)) = -v (.inr (.inl (i.castAdd m))) := by
    have he : (d i : ℂ) * (-v (.inr (.inr i))) =
        (d i : ℂ) * v (.inr (.inl (i.castAdd m))) := by
      simpa only [mul_neg, neg_mul] using hlp i
    exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hdi he)
  have ht (j : Fin m) : v (.inl (.inl (j.natAdd s))) = 0 ∧
      v (.inr (.inl (j.natAdd s))) = 0 := by
    have hu : 0 = (d i : ℂ) * v (.inl (.inl (j.natAdd s))) := by
      simpa only [quaternionicResidualSplitMatrix_upper_tail, Pi.smul_apply, smul_eq_mul] using
        congrFun hv (.inl (.inl (j.natAdd s)))
    have hl : 0 = (d i : ℂ) * v (.inr (.inl (j.natAdd s))) := by
      simpa only [quaternionicResidualSplitMatrix_lower_tail, Pi.smul_apply, smul_eq_mul] using
        congrFun hv (.inr (.inl (j.natAdd s)))
    exact ⟨(mul_eq_zero.mp hu.symm).resolve_left hdi, (mul_eq_zero.mp hl.symm).resolve_left hdi⟩
  have htail (j : Fin m) : j.natAdd s ≠ i.castAdd m := by
    intro he
    have he' := congrArg Fin.val he
    simp only [Fin.val_natAdd, Fin.val_castAdd] at he'
    omega
  ext ((j | j) | (j | j))
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · by_cases hk : k = i
      · subst k; simp [quaternionicResidualSplitVector]
      · simp [quaternionicResidualSplitVector, Pi.single_apply, Fin.castAdd_inj, hk, (hu0 k hk).1]
    · simp [quaternionicResidualSplitVector, Pi.single_apply, htail, (ht _).1]
  · by_cases hj : j = i
    · subst j; simpa [quaternionicResidualSplitVector] using hui
    · simp [quaternionicResidualSplitVector, Pi.single_apply, hj, (hu0 j hj).2]
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · by_cases hk : k = i
      · subst k; simp [quaternionicResidualSplitVector]
      · simp [quaternionicResidualSplitVector, Pi.single_apply, Fin.castAdd_inj, hk, (hl0 k hk).1]
    · simp [quaternionicResidualSplitVector, Pi.single_apply, htail, (ht _).2]
  · by_cases hj : j = i
    · subst j; simpa [quaternionicResidualSplitVector] using hli
    · simp [quaternionicResidualSplitVector, Pi.single_apply, hj, (hl0 j hj).2]

/-- The defining eigenspace of a nonzero regular split line is precisely a copy of `ℂ²`. -/
def quaternionicResidualSplitEigenspaceEquiv (i : Fin s) (hi : d i ≠ 0)
    (hreg : Function.Injective (fun j ↦ d j ^ 2)) :
    (ℂ × ℂ) ≃ₗ[ℂ] Module.End.eigenspace (Matrix.toLinAlgEquiv' H) (d i : ℂ) := by
  let f := (quaternionicResidualSplitVector s m i).codRestrict
    (Module.End.eigenspace (Matrix.toLinAlgEquiv' H) (d i : ℂ))
    (fun z ↦ Module.End.mem_eigenspace_iff.mpr (quaternionicResidualSplitVector_eigen s m d i z))
  apply LinearEquiv.ofBijective f
  constructor
  · intro z w he
    exact quaternionicResidualSplitVector_injective s m i (congrArg Subtype.val he)
  · intro v
    refine ⟨(v.val (.inl (.inl (i.castAdd m))), v.val (.inr (.inl (i.castAdd m)))), Subtype.ext ?_⟩
    exact (quaternionicResidualSplit_eigenvector_eq s m d i hi hreg v.val
      (Module.End.mem_eigenspace_iff.mp v.property)).symm

end ClassicalFPP.SectionFive
