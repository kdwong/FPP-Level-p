import ClassicalFPP.SectionFourTrivialDetection
import ClassicalFPP.SectionFourOriginalCompactSemisimple
import ClassicalFPP.SectionFourOriginalCompactHighestCriterion
import ClassicalFPP.SectionFourOriginalHighestDominance
import ClassicalFPP.SectionFourOriginalTensorDifferential
import ClassicalFPP.OriginalCompactHighestGrading
import ClassicalFPP.RationalIsotypicExhaustion

/-! Detection among the original compact constituents in Proposition 4.10. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

local notation "I" => Fin (n + 1)
local notation "M" => Matrix I I ℂ
local notation "W" => symmetricMatrices I
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "H" => matrixDiagonalLie (n + 1)
local notation "N⁺" => matrixUpperStrictLie (n + 1)
local notation "χ" μ => matrixRowWeight (n + 1) (fun i ↦ ((μ i : ℤ) : ℂ))
local notation "Space" δ => Fin (δ).dim → ℂ
local notation "ρ" δ => originalCompactMatrixAction (n + 1) (δ).action
local notation "ω" μ => originalNativeCompactWeight (n + 1) (fun i ↦ ((μ i : ℤ) : ℂ))

private local instance (δ : CompactType A₀) : LieRingModule M (Space δ) := LieRingModule.compLieHom _ (ρ δ)
private local instance (δ : CompactType A₀) : LieModule ℂ M (Space δ) := LieModule.compLieHom _ (ρ δ)
private local instance : LieRingModule M W := LieRingModule.compLieHom W symmetricMatrixLieHom
private local instance : LieModule ℂ M W := LieModule.compLieHom W symmetricMatrixLieHom

private theorem bracket_of_strictUpper {U : Type*} [AddCommGroup U] [Module ℂ U]
    [LieRingModule M U] [LieModule ℂ M U] (u : U)
    (hu : ∀ i j : I, i < j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0) :
    ∀ X ∈ N⁺, ⁅X, u⁆ = 0 := fun X hX ↦
  matrix_positive_annihilates_of_units u hu ⟨X, hX⟩

private theorem original_highest_matrix (δ : CompactType A₀) (η : I → ℤ)
    (hη : (D).IsHighestWeight δ (ω η)) : ∃ v : Space δ, IsHighestWeightVector H N⁺ (χ η) v := by
  obtain ⟨v, hv, hd, he⟩ := originalCompactType_matrixHighestWeight δ η hη
  refine ⟨v, hv, (LieModule.mem_weightSpace _ _).mpr (fun X ↦ ?_),
    bracket_of_strictUpper v he⟩
  have h := hd X.val.diag
  rw [X.property.diagonal_diag] at h
  exact h

/-- The decomposition of the original compact tensor product contains a
constituent of highest weight `τ` with first entry at most `A+1` on which
the moving-line evaluation is nonzero. The resulting `τ/η` is a horizontal
strip of size two. -/
theorem exists_trivialLine_detecting_compactType
    (δ : CompactType A₀) (η : I → ℤ) (hη : (D).IsHighestWeight δ (ω η))
    (cap : ℤ) (hcap : η 0 ≤ cap)
    (d : RationalRepresentation A₀ W)
    (hd : originalCompactMatrixAction (n + 1) d = symmetricMatrixLieHom)
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    (S : Finset I) (a : I) (ha : a ∈ S) (φ : (Space δ) →ₗ[ℂ] F) (w : Space δ) (ξ : ℤ)
    (hw : (ρ δ) (Matrix.single a a 1) w = (ξ : ℂ) • w)
    (hφ : φ w ≠ 0) (hparity : ξ % 2 ≠ cap % 2) :
    ∃ (γ : CompactType A₀) (τ : I → ℤ), (D).IsHighestWeight γ (ω τ) ∧
      τ 0 ≤ cap + 1 ∧ IsHorizontalTwoStrip η τ ∧
      letI := γ.action
      letI := compactPieriTensorCoaction δ d
      ∃ (f : TauCeti.Comodule.Hom ℂ A (Space γ) ((Space δ) ⊗[ℂ] W)) (u : Space γ),
        movingLineTensorEvaluation S φ (f u) ≠ 0 := by
  classical
  let c := compactPieriTensorCoaction δ d
  letI := c
  let Φ := movingLineTensorEvaluation S φ
  let Ω := matrixCrossCasimir (ρ δ) symmetricMatrixLieHom
  let T := Φ.comp (Ω - (2 * (cap : ℂ)) • LinearMap.id)
  have hT : T (w ⊗ₜ[ℂ] symmetricRoot a a) ≠ 0 :=
    movingLineTensorEvaluation_shiftedCasimir_ne_zero (ρ δ) S a ha φ w ξ cap hw hφ hparity
  obtain ⟨v, hv⟩ := original_highest_matrix δ η hη
  have hηdom := originalCompactType_highestWeight_antitone δ η hη
  letI (γ : CompactType A₀) : LieModule.IsIrreducible ℂ M (Space γ) :=
    originalCompactType_matrixLieIrreducible_algebraic n
      (compactCoordinateAlgebraicPointsSeparate (n + 1)) γ (compactOriginalCoordinate_connected (n + 1))
  have hwhole := CompactType.iSup_isotypic_eq_top c (originalCompact_isLinearlyReductive (n + 1))
  by_contra hn
  apply hT
  have hker : (⨆ γ : CompactType A₀, γ.isotypic c) ≤ T.ker := by
    apply iSup_le
    intro γ
    letI := γ.action
    apply iSup_le
    intro f
    rintro _ ⟨x, rfl⟩
    change T (f x) = 0
    by_cases hf : f.toLinearMap = 0
    · change T (f.toLinearMap x) = 0
      rw [hf, LinearMap.zero_apply, map_zero]
    let j : MatrixTensorIntertwiner (ρ δ) symmetricMatrixLieHom (ρ γ) :=
      ⟨f.toLinearMap, fun Y u ↦ by
        have he := (differential_natural (originalCompactTangentEquiv (n + 1)
          ((originalNativeCompactLieEquiv (n + 1)).symm Y)) f u).symm
        change f.toLinearMap ((ρ γ) Y u) = originalCompactMatrixAction (n + 1) c Y (f u) at he
        rwa [originalCompactPieriTensor_matrixAction, hd, matrixTensorLieHom_apply] at he⟩
    have hj := j.injective_of_irreducible (matrixActionIrreducible_of_lie _
      (inferInstance : LieModule.IsIrreducible ℂ M (Space γ))) hf
    let g : (Space γ) →ₗ⁅ℂ,M⁆ (Space δ) ⊗[ℂ] W :=
      ⟨f.toLinearMap, fun {Y u} ↦ by
        change f.toLinearMap ((ρ γ) Y u) = matrixTensorLieHom (ρ δ) symmetricMatrixLieHom Y (f.toLinearMap u)
        rw [matrixTensorLieHom_apply]
        exact j.intertwines Y u⟩
    have hg : Function.Injective g := hj
    letI : Nontrivial (Space γ) := γ.simple.1
    obtain ⟨ζ, u, hu, huD, huE⟩ := matrix_highest_vector_exists (n + 1) (V := (Space γ))
    have hgD (X : H) : ⁅(X : M), g u⁆ = ζ X • g u := by
      rw [← g.map_lie, huD X, map_smul]
    have hgE (X : M) (hX : X ∈ N⁺) : ⁅X, g u⁆ = 0 := by
      rw [← g.map_lie, bracket_of_strictUpper u huE X hX, map_zero]
    let α (i : I) := ζ (matrixDiagonalUnit (n + 1) i)
    have hα : matrixRowWeight (n + 1) α = ζ := by
      ext X
      have he : ∑ i, X.val i i • matrixDiagonalUnit (n + 1) i = X := by
        apply Subtype.ext
        ext i j
        by_cases hij : i = j
        · subst j
          simp [matrixDiagonalUnit_coe, Matrix.sum_apply, Matrix.single_apply, eq_comm]
        · have hzero : X.val i j = 0 := X.property hij
          have h : ∀ k : I, ¬ (k = i ∧ k = j) := fun k hk ↦ hij (hk.1.symm.trans hk.2)
          simp [matrixDiagonalUnit_coe, Matrix.sum_apply, h, hzero]
      change (∑ i, α i * X.val i i) = ζ X
      calc
        _ = ζ (∑ i, X.val i i • matrixDiagonalUnit (n + 1) i) := by
          simp [α, mul_comm]
        _ = ζ X := congrArg ζ he
    have hgu : IsHighestWeightVector H N⁺ (matrixRowWeight (n + 1) α) (g u) :=
      ⟨fun h ↦ hu (hg (h.trans g.map_zero.symm)), (LieModule.mem_weightSpace _ _).mpr
        (fun X ↦ by rw [hα]; exact hgD X), hgE⟩
    obtain ⟨B, hB, hBdiag, hBflat⟩ := symmetricSquare_highestWeight_matrix_complex η α hηdom v hv.1
      ((LieModule.mem_weightSpace _ _).mp hv.2.1)
      (fun i j hij ↦ hv.2.2 _ (by
        rw [matrixUpperStrictLie_mem_iff]
        intro i' j' h'
        simp only [Matrix.single_apply, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩
        exact (hij.not_ge h').elim)) (g u) hgu
    obtain ⟨i, j, _, hij⟩ := symmetricSquare_weight_entries_complex (fun l ↦ (η l : ℂ)) α B hB hBdiag
    let τ (l : I) : ℤ := η l + (if l = i then 1 else 0) + (if l = j then 1 else 0)
    have hτ (l : I) : (τ l : ℂ) = α l := by simpa [τ] using (hij l).symm
    have hχ : (χ τ) = ζ := by simpa only [hτ] using hα
    have huτ : IsHighestWeightVector H N⁺ (χ τ) u :=
      ⟨hu, (LieModule.mem_weightSpace _ _).mpr (fun X ↦ by rw [hχ]; exact huD X),
        bracket_of_strictUpper u huE⟩
    have hγ : (D).IsHighestWeight γ (ω τ) := by
      apply originalCompactType_highest_of_matrix_equations (n + 1) γ _ u hu
      · intro k
        have he := huD (matrixDiagonalParameter (n + 1) k)
        rw [← hχ] at he
        change (ρ γ) (Matrix.diagonal k) u = (∑ i, (τ i : ℂ) * (Matrix.diagonal k) i i) • u at he
        simpa only [Matrix.diagonal_apply_eq] using he
      · intro X hX
        exact huτ.2.2 X (by rwa [matrixUpperStrictLie_mem_iff])
    by_cases hbound : τ 0 ≤ cap + 1
    · have hΦ (y : Space γ) : Φ (f y) = 0 := by
        by_contra h
        exact hn ⟨γ, τ, hγ, hbound, symmetricSquare_highestWeight_horizontalStrip η τ hηdom
          (originalCompactType_highestWeight_antitone γ τ hγ) B hB
          (by simpa only [Int.cast_sub, hτ] using hBdiag) hBflat, f, y, h⟩
      have hΩ := symmetricSquare_crossCasimir_of_highest η τ v hv u huτ g x
      change Ω (f x) = _ • f x at hΩ
      change Φ (Ω (f x) - (2 * (cap : ℂ)) • f x) = 0
      simp only [hΩ, map_sub, map_smul, hΦ x, smul_zero, sub_zero]
    · have hΩ := symmetricSquare_crossCasimir_of_highest_above_cap η τ cap hηdom hcap
        (lt_of_not_ge hbound) v hv u huτ g hg x
      change Ω (f x) = (2 * (cap : ℂ)) • f x at hΩ
      change Φ (Ω (f x) - (2 * (cap : ℂ)) • f x) = 0
      rw [hΩ, sub_self, map_zero]
  rw [hwhole] at hker
  exact hker (by trivial)

end ClassicalFPP.SectionFour
