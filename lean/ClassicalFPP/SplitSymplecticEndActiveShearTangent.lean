import ClassicalFPP.SplitSymplecticEndActiveShearLie

/-! Tangents of curves in the original real line parabolic. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

private theorem matrix_mul_hasDerivAt_entries {ι : Type*} [Fintype ι]
    (A B : ℝ → Matrix ι ι ℝ) (A' B' : Matrix ι ι ℝ)
    (hA : ∀ i j, HasDerivAt (fun t : ℝ ↦ A t i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t : ℝ ↦ B t i j) (B' i j) 0)
    (i j : ι) :
    HasDerivAt (fun t : ℝ ↦ (A t * B t) i j)
      ((A' * B 0 + A 0 * B') i j) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ ↦ (hA i k).mul (hB k j))
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using h

theorem realLineParabolic_tangent_line (m : ℕ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0) :
    Y *ᵥ (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ)) =
      Y (Sum.inl 0) (Sum.inl 0) •
        Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℝ) := by
  rw [Matrix.mulVec_single_one]
  funext j
  by_cases hj : j = Sum.inl (0 : Fin (m + 1))
  · subst j
    simp
  · have hzero (t : ℝ) :
        (p t).val.val j (Sum.inl (0 : Fin (m + 1))) = 0 := by
      have h := congrFun (realLineScalar_action (m + 1) 0 (p t)) j
      simpa [Matrix.mulVec_single_one, Pi.smul_apply,
        Pi.single_apply, hj] using h
    have heq : (fun t : ℝ ↦ (p t).val.val j (Sum.inl 0)) =
        (fun _ : ℝ ↦ (0 : ℝ)) := by
      funext t
      exact hzero t
    have hd := hY j (Sum.inl 0)
    rw [heq] at hd
    have hz : Y j (Sum.inl 0) = 0 :=
      hd.unique (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    simp [Pi.smul_apply, hj, hz]

theorem realLineParabolic_tangent_symplectic (m : ℕ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (p₀ : p 0 = 1)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0) :
    Y ∈ LieAlgebra.Symplectic.sp (Fin (m + 1)) ℝ := by
  let M : ℝ → Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ := fun t ↦ (p t).val.val
  let J₀ := Matrix.J (Fin (m + 1)) ℝ
  let Z : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ := 0
  have hM₀ : M 0 = 1 := by simp [M, p₀]
  have hM : ∀ i j, HasDerivAt (fun t : ℝ ↦ M t i j) (Y i j) 0 := hY
  have hT : ∀ i j, HasDerivAt (fun t : ℝ ↦ (M t).transpose i j)
      (Y.transpose i j) 0 := fun i j ↦ hY j i
  have hJ : ∀ i j, HasDerivAt (fun _ : ℝ ↦ J₀ i j) 0 0 :=
    fun i j ↦ hasDerivAt_const (x := (0 : ℝ)) (J₀ i j)
  have hTJ : ∀ i j, HasDerivAt
      (fun t : ℝ ↦ ((M t).transpose * J₀) i j)
      ((Y.transpose * J₀ + (M 0).transpose * Z) i j) 0 :=
    matrix_mul_hasDerivAt_entries (fun t ↦ (M t).transpose)
      (fun _ ↦ J₀) Y.transpose Z hT hJ
  have hprod (i j) : HasDerivAt
      (fun t : ℝ ↦ ((M t).transpose * J₀ * M t) i j)
      (((Y.transpose * J₀ + (M 0).transpose * Z) * M 0 +
        ((M 0).transpose * J₀) * Y) i j) 0 :=
    matrix_mul_hasDerivAt_entries
      (fun t ↦ (M t).transpose * J₀) M
      (Y.transpose * J₀ + (M 0).transpose * Z) Y hTJ hM i j
  have hzero : Y.transpose * J₀ + J₀ * Y = 0 := by
    ext i j
    have heq : (fun t : ℝ ↦ ((M t).transpose * J₀ * M t) i j) =
        (fun _ : ℝ ↦ J₀ i j) := by
      funext t
      exact congrFun (congrFun
        (SymplecticGroup.mem_iff'.mp (p t).val.property) i) j
    have hd := hprod i j
    rw [heq] at hd
    have hz := hd.unique (hasDerivAt_const (x := (0 : ℝ)) (J₀ i j))
    simpa [hM₀, Z, Matrix.mul_assoc] using hz
  change Y ∈ skewAdjointMatricesSubmodule J₀
  rw [mem_skewAdjointMatricesSubmodule]
  change Y.transpose * J₀ = J₀ * (-Y)
  calc
    Y.transpose * J₀ = (Y.transpose * J₀ + J₀ * Y) - J₀ * Y := by abel
    _ = -(J₀ * Y) := by rw [hzero]; simp
    _ = J₀ * (-Y) := by rw [Matrix.mul_neg]

/-- The complex parabolic tangent determined by a differentiable curve in
the original real parabolic through the identity. -/
def activeShearCurveTangent (m : ℕ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (p₀ : p 0 = 1)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0) :
    endLineStabilizer (0 : Fin (m + 1)) :=
  ⟨activeShearComplexTangent m Y,
    activeShearComplexTangent_mem_stabilizer m Y
      (Y (Sum.inl 0) (Sum.inl 0))
      (realLineParabolic_tangent_symplectic m p Y p₀ hY)
      (realLineParabolic_tangent_line m p Y hY)⟩

theorem activeShearCurveTangent_character (m : ℕ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (p₀ : p 0 = 1)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0) :
    endLineCharacter 0 (activeShearCurveTangent m p Y p₀ hY) =
      (algebraMap ℝ ℂ) (Y (Sum.inl 0) (Sum.inl 0)) :=
  endLineCharacter_activeShearComplexTangent m Y
    (Y (Sum.inl 0) (Sum.inl 0))
    (realLineParabolic_tangent_line m p Y hY)
    (activeShearCurveTangent m p Y p₀ hY) rfl

theorem activeShearCurveTangent_residual (m : ℕ)
    (p : ℝ → realLineParabolic (m + 1) (0 : Fin (m + 1)))
    (Y : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) ℝ)
    (p₀ : p 0 = 1)
    (hY : ∀ i j, HasDerivAt (fun t : ℝ ↦ (p t).val.val i j) (Y i j) 0)
    (u v : Fin m ⊕ Fin m) :
    (endResidualLieHom 0 (activeShearCurveTangent m p Y p₀ hY)).val
      (activeResidualIndex m u) (activeResidualIndex m v) =
    (algebraMap ℝ ℂ) (Y (realEndResidualIndex m u)
      (realEndResidualIndex m v)) :=
  endResidualLieHom_activeShearComplexTangent m Y
    (activeShearCurveTangent m p Y p₀ hY) rfl u v

end ClassicalFPP.SplitSymplecticEnd
