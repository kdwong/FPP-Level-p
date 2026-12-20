import ClassicalFPP.SplitSymplecticEndNormalization
import ClassicalFPP.SplitSymplecticEndBranching

/-! The normalized inducing action on the symplectic end component.

Put `A = card I`. The source and target compact representations are
`det^A ⊗ (ℂ^I)*` and `det^A ⊗ ℂ^I`. The usual inclusion of the target in
their symmetric-square tensor product is written using symmetric matrices.
The normalized parabolic action minus the compact differential has
coefficient `x + A` on this entire component. The complementary symplectic
representation is arbitrary; its contribution vanishes on the component.
-/

noncomputable section
open MvPolynomial
open scoped BigOperators TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The symmetric matrix representing `X j * linearPolynomial v`. -/
def endTargetMatrix (v : I → ℂ) (j : I) : Matrix I I ℂ :=
  fun a b ↦ ((if a = j then v b else 0) + (if b = j then v a else 0)) / 2

theorem endTargetMatrix_symmetric (v : I → ℂ) (j : I) :
    (endTargetMatrix v j).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, endTargetMatrix, add_comm]

theorem quadraticPolynomial_endTargetMatrix (v : I → ℂ) (j : I) :
    quadraticPolynomial (endTargetMatrix v j) =
      X j * linearPolynomial v := by
  have hl : linearPolynomial v = ∑ a, C (v a) * X a := by
    simp only [linearPolynomial, Module.Basis.constr_apply_fintype,
      Pi.basisFun_equivFun, LinearEquiv.refl_apply, smul_eq_C_mul]
  have hc (a b : I) : C (endTargetMatrix v j a b) * X a * X b =
      (if a = j then C (1 / 2 : ℂ) * (X j * (C (v b) * X b)) else 0) +
      (if b = j then C (1 / 2 : ℂ) * (X j * (C (v a) * X a)) else 0) := by
    simp only [endTargetMatrix, div_eq_mul_inv, map_mul, map_add]
    split_ifs <;> simp_all <;> ring
  simp only [quadraticPolynomial, hc, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [← Finset.mul_sum]
  rw [← add_mul,
    ← map_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, map_one, one_mul, ← hl]

/-- These tensor coordinates are the canonical defining inclusion, so
the component is the target representation in the manuscript. -/
theorem endTargetMatrix_tensor_coordinates (v : I → ℂ) :
    (fun j ↦ quadraticPolynomial (endTargetMatrix v j)) =
      tensorInclusion (linearPolynomial v) := by
  funext j
  exact quadraticPolynomial_endTargetMatrix v j

theorem endTargetMatrix_active (v : I → ℂ) (i : I) :
    endTargetMatrix v i i i = v i := by
  simp [endTargetMatrix]

theorem endTargetMatrix_residual (v : I → ℂ) (i : I) :
    (endTargetMatrix v i).submatrix (fun j : {j : I // j ≠ i} ↦ j.val)
      (fun j : {j : I // j ≠ i} ↦ j.val) = 0 := by
  ext a b
  simp [endTargetMatrix, a.property, b.property]

theorem endTargetMatrix_compact_sum (v : I → ℂ) (i : I) :
    (∑ j, determinantDualAction (Fintype.card I : ℂ)
      (endCompactPart i (endTargetMatrix v j)) (Pi.single j 1) i) = 0 := by
  simp_rw [endCompactPart_dual_action]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [endTargetMatrix, eq_comm, Finset.sum_add_distrib, nsmul_eq_mul]
  ring_nf
  simp [Finset.sum_add_distrib, eq_comm, nsmul_eq_mul]
  <;> ring

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- Evaluation of the source compact type in its prescribed inducing
line, with a fixed vector `h` in the lowest complementary compact type. -/
def endSourceEvaluation (i : I) (h : H) : (I → ℂ) →ₗ[ℂ] H :=
  (LinearMap.toSpanSingleton ℂ H h).comp (LinearMap.proj i)

@[simp] theorem endSourceEvaluation_apply (i : I) (h : H) (w : I → ℂ) :
    endSourceEvaluation i h w = w i • h := rfl

/-- The normalized inducing action minus the source compact differential,
restricted to the canonical target inclusion. -/
def endTargetInducingEvaluation (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (x : ℂ) (h : H) (v : I → ℂ) : H :=
  ∑ j, (endNormalizedInducingAction i σ x
      ⟨endParabolicPart i (endTargetMatrix v j),
        endParabolicPart_mem_stabilizer i _ (endTargetMatrix_symmetric v j)⟩
      (endSourceEvaluation i h (Pi.single j 1)) -
    endSourceEvaluation i h (determinantDualAction (Fintype.card I : ℂ)
      (endCompactPart i (endTargetMatrix v j)) (Pi.single j 1)))

theorem endTargetMatrix_derived_term_zero (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (h : H) (v : I → ℂ) :
    (∑ j, σ (endResidualLieHom i
      ⟨endParabolicPart i (endTargetMatrix v j),
        endParabolicPart_mem_stabilizer i _ (endTargetMatrix_symmetric v j)⟩)
      (endSourceEvaluation i h (Pi.single j 1))) = 0 := by
  have hr : endResidualLieHom i
      ⟨endParabolicPart i (endTargetMatrix v i),
        endParabolicPart_mem_stabilizer i _ (endTargetMatrix_symmetric v i)⟩ = 0 := by
    apply Subtype.ext
    change (endParabolicPart i (endTargetMatrix v i)).submatrix
      (residualIndex i) (residualIndex i) = 0
    rw [endParabolicPart_residual, endTargetMatrix_residual]
    simp [upperRight]
  rw [Finset.sum_eq_single i]
  · rw [hr, map_zero, LinearMap.zero_apply]
  · intro j _ hji
    simp [Pi.single_apply, Ne.symm hji]
  · simp

/-- The full normalized end coefficient is `x + A`, with `A = card I`.
In particular, no derived-Levi vanishing hypothesis is required. -/
theorem endTargetInducingEvaluation_eq (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (x : ℂ) (h : H) (v : I → ℂ) :
    endTargetInducingEvaluation i σ x h v =
      ((x + (Fintype.card I : ℂ)) * v i) • h := by
  unfold endTargetInducingEvaluation
  simp_rw [endNormalizedInducingAction_apply]
  simp_rw [endParabolicPart_character i _ (endTargetMatrix_symmetric v _)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [endTargetMatrix_derived_term_zero]
  simp only [endSourceEvaluation_apply, smul_smul, ← Finset.sum_smul]
  rw [endTargetMatrix_compact_sum, zero_smul, sub_zero, zero_add]
  simp [Pi.single_apply, mul_ite, eq_comm, endTargetMatrix_active]

/-- The detecting evaluation on the target is nonzero, including when
the complementary symplectic group has rank zero. -/
theorem endTargetInducingEvaluation_nonzero (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (x : ℂ) (h : H) (hh : h ≠ 0) (hx : x + (Fintype.card I : ℂ) ≠ 0) :
    endTargetInducingEvaluation i σ x h (Pi.single i 1) ≠ 0 := by
  rw [endTargetInducingEvaluation_eq]
  simpa using smul_ne_zero hx hh

section AmbientAction

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- Application of the ambient symplectic Lie action to the canonical
inclusion of the target compact representation. -/
def endTargetAmbientAction
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (T : (I → ℂ) →ₗ[ℂ] S) (v : I → ℂ) : S :=
  ∑ j, Γ ⟨upperRight (endTargetMatrix v j),
    upperRight_mem_symplectic _ (endTargetMatrix_symmetric v j)⟩ (T (Pi.single j 1))

/-- Lemma 4.8 in the normalized compact picture. The hypotheses are the
parabolic evaluation identity and the prescribed source compact type.
The target coefficient is deduced for the original ambient Lie action. -/
theorem symplectic_end_transition (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (ε : S →ₗ[ℂ] H) (T : (I → ℂ) →ₗ[ℂ] S) (x : ℂ) (h : H)
    (hP : ∀ (Y : endLineStabilizer i) (s : S),
      ε (Γ ⟨Y.val, Y.property.1⟩ s) = endNormalizedInducingAction i σ x Y (ε s))
    (hK : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
      Γ ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
        T (determinantDualAction (Fintype.card I : ℂ) M w))
    (hT : ε.comp T = endSourceEvaluation i h) (v : I → ℂ) :
    ε (endTargetAmbientAction Γ T v) = ((x + (Fintype.card I : ℂ)) * v i) • h := by
  rw [← endTargetInducingEvaluation_eq i σ x h v]
  unfold endTargetAmbientAction endTargetInducingEvaluation
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let s := endTargetMatrix v j
  have hs := endTargetMatrix_symmetric v j
  have hsplit : (⟨upperRight s, upperRight_mem_symplectic s hs⟩ :
      LieAlgebra.Symplectic.sp I ℂ) =
      ⟨endParabolicPart i s, endParabolicPart_mem_symplectic i s hs⟩ -
        ⟨compactBlock (endCompactPart i s), compactBlock_mem_symplectic _⟩ := by
    apply Subtype.ext
    change upperRight s = (upperRight s + compactBlock (endCompactPart i s)) -
      compactBlock (endCompactPart i s)
    abel
  rw [hsplit, map_sub, LinearMap.sub_apply, map_sub]
  rw [hP ⟨endParabolicPart i s, endParabolicPart_mem_stabilizer i s hs⟩, hK]
  have he (w : I → ℂ) : ε (T w) = endSourceEvaluation i h w := LinearMap.congr_fun hT w
  rw [he, he]

end AmbientAction

end ClassicalFPP.SplitSymplecticEnd
