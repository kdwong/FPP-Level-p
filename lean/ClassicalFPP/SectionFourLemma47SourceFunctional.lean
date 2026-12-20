import ClassicalFPP.SectionFourLemma47Original
import ClassicalFPP.SectionFourLemma47ResidualScalar
import ClassicalFPP.SectionFourLemma47DiagonalAction

/-! The functional on a maximal weight line, in native compact coordinates. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "I" => Fin (n + 1)
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "C" => ℂ ⊗[ℝ] A₀
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "M" => Matrix I I ℂ
local notation "H" => matrixDiagonalLie (n + 1)
local notation "χ" β => matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ))
local notation "ρ" δ => originalCompactMatrixAction (n + 1) (δ).action

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp I ℝ) := isKilling_sp
private local instance (δ : CompactType A₀) : LieRingModule M (V δ) :=
  LieRingModule.compLieHom (V δ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule ℂ M (V δ) :=
  LieModule.compLieHom (V δ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule.IsIrreducible ℂ M (V δ) :=
  originalCompactType_matrixLieIrreducible_algebraic n
    (compactCoordinateAlgebraicPointsSeparate (n + 1)) δ (compactOriginalCoordinate_connected (n + 1))

private abbrev originalDiagonalWeightVector (δ : CompactType A₀) (β : I → ℤ) (v : V δ) : Prop :=
  ∀ h : H, (ρ δ) (h : M) v = (χ β) h • v

/-- The upper bound for the highest coordinates bounds all the
diagonal coordinates of every nonzero weight vector. -/
theorem lemma47_original_weight_cap (δ : CompactType A₀) (μ : I → ℤ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (A : ℤ) (hA : ∀ i, μ i ≤ A) (β : I → ℤ) (v : V δ) (hv : v ≠ 0)
    (h : originalDiagonalWeightVector δ β v) :
    ∀ i, β i ≤ A := by
  obtain ⟨u, hu, huD, huE⟩ := originalCompactType_matrixHighestWeight δ μ hδ
  have hd (X : H) : (ρ δ) (X : M) u = (χ μ) X • u := by
    have hX := huD X.val.diag
    rw [X.property.diagonal_diag] at hX
    exact hX
  have hineq := matrix_weight_permuted_diagonal_le μ β u hu v hv hd huE h
  exact (matrix_weight_bounds_of_diagonal_inequalities μ β A (A + A) hineq hA
    (fun i j _ ↦ add_le_add (hA i) (hA j))).2.1

private theorem original_linearMaps_eq_of_weights {E : Type*} [AddCommGroup E] [Module ℂ E]
    (δ : CompactType A₀) (μ : I → ℤ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (f g : (V δ) →ₗ[ℂ] E)
    (h : ∀ (β : I → ℤ) (y : V δ), y ≠ 0 → originalDiagonalWeightVector δ β y → f y = g y) :
    f = g := by
  by_contra hn
  obtain ⟨β, y, hy, hwt⟩ := lemma47_original_map_detects_diagonal_weight δ μ hδ (f - g) (sub_ne_zero.mpr hn)
  have hy₀ : y ≠ 0 := fun he ↦ hy (by rw [he, map_zero])
  exact hy (sub_eq_zero.mpr (h β y hy₀ hwt))

/-- A weight attaining the coordinate bound on a block has a normalized
functional of the same diagonal character. On matrices supported
within that block the functional has the scalar trace differential. -/
theorem lemma47_original_weight_functional (δ : CompactType A₀) (μ : I → ℤ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (A : ℤ) (hA : ∀ i, μ i ≤ A) (β₀ : I → ℤ) (u : V δ) (hu : u ≠ 0)
    (huD : originalDiagonalWeightVector δ β₀ u) :
    ∃ f : (V δ) →ₗ[ℂ] ℂ, f u = 1 ∧
      (∀ (p : C →ₐ[ℂ] ℂ) (z : I → ℂˣ),
        ((TauCeti.GeneralLinear.genericMatrix ℂ (n + 1)).map (lemma47NativeCompactHopfEquiv (n + 1))).map p =
          Matrix.diagonal (fun i ↦ (z i : ℂ)) →
        ∀ v, f (atPoint p δ.action v) = (∏ i, (((z i) ^ β₀ i : ℂˣ) : ℂ)) • f v) ∧
      (∀ X : M, (∀ i j, X i j ≠ 0 → β₀ i = A ∧ β₀ j = A) →
        ∀ v, f ((ρ δ) X v) = ((A : ℂ) * X.trace) • f v) := by
  classical
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hu
  let c := corestrictRationalComodule (lemma47NativeDiagonalCoordinate (n + 1)).toCoalgHom δ.action
  let f := l.comp (diagonalLaurentWeightProjection c β₀)
  have hpr (β : I → ℤ) (y : V δ) (h : originalDiagonalWeightVector δ β y) :
      f y = if β = β₀ then l y else 0 := by
    have hd := lemma47OriginalDiagonalWeight_coact (n + 1) δ.action β y
      ((lemma47_original_diagonal_units_iff δ.action β y).mp h)
    change l (diagonalLaurentWeightProjection c β₀ y) = _
    rw [diagonalLaurentWeightProjection_of_coact c β β₀ y hd]
    split <;> simp
  refine ⟨f, by rw [hpr β₀ u huD, if_pos rfl, hl], ?_, ?_⟩
  · intro p z hp
    let a := ∏ i, (((z i) ^ β₀ i : ℂˣ) : ℂ)
    have hf : f.comp (atPoint p δ.action) = a • f := by
      apply original_linearMaps_eq_of_weights δ μ hδ
      intro β y _ h
      change f (atPoint p δ.action y) = a • f y
      rw [lemma47OriginalDiagonalWeight_atNativeDiagonalPoint (n + 1) δ.action β y
        ((lemma47_original_diagonal_units_iff δ.action β y).mp h) p z hp, map_smul, hpr β y h]
      by_cases he : β = β₀
      · subst β
        rfl
      · rw [if_neg he, smul_zero, smul_zero]
    exact LinearMap.congr_fun hf
  · intro X hX
    have hf : f.comp ((ρ δ) X) = ((A : ℂ) * X.trace) • f := by
      apply original_linearMaps_eq_of_weights δ μ hδ
      intro β y hy h
      have hcap := lemma47_original_weight_cap δ μ hδ A hA β y hy h
      have hunit (i j : I) : f ((ρ δ) (Matrix.single i j (X i j)) y) =
          (if j = i then (A : ℂ) * X i i else 0) • f y := by
        by_cases hzero : X i j = 0
        · by_cases he : j = i
          · subst j
            simp [hzero]
          · simp [hzero, he]
        have hmax := hX i j hzero
        rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by simp,
          map_smul, LinearMap.smul_apply, map_smul]
        by_cases he : j = i
        · subst j
          rw [if_pos rfl, (lemma47_original_diagonal_units_iff δ.action β y).mp h i, map_smul,
            smul_smul, mul_comm (X i i)]
          by_cases hb : β = β₀
          · subst β
            rw [hmax.1]
          · rw [hpr _ _ h, if_neg hb, smul_zero, smul_zero]
        · rw [if_neg he, zero_smul]
          let γ : I → ℤ := fun l ↦ β l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))
          have hγ : γ ≠ β₀ := by
            intro hγ'
            have hj := congrFun hγ' j
            change β j + ((if j = i then 1 else 0) - (if j = j then 1 else 0)) = β₀ j at hj
            simp [he, hmax.2] at hj
            have hj' := hcap j
            omega
          have hwt : originalDiagonalWeightVector δ γ ((ρ δ) (Matrix.single i j (1 : ℂ)) y) :=
            lemma47_matrixUnit_weightShift β y h i j
          rw [hpr γ _ hwt, if_neg hγ, smul_zero]
      change f ((ρ δ) X y) = ((A : ℂ) * X.trace) • f y
      nth_rw 1 [Matrix.matrix_eq_sum_single X]
      simp only [map_sum, LinearMap.sum_apply, hunit, ← Finset.sum_smul]
      congr 1
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.trace, Matrix.diag, Finset.mul_sum]
    exact LinearMap.congr_fun hf

end ClassicalFPP.SectionFour
