import ClassicalFPP.SectionSixResidualRestriction

/-! The residual orthogonal algebra in the zero grading coordinates. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]
  (opp : J → J) (ho : Function.Involutive opp)
  (g : J → ℝ) (hg : ∀ i, g (opp i) = -g i)

abbrev OrthogonalZeroIndex := {i : J // g i = 0}

instance orthogonalZeroIndexFintype : Fintype (OrthogonalZeroIndex g) := Fintype.ofFinite _

def orthogonalZeroOpposite : OrthogonalZeroIndex g → OrthogonalZeroIndex g :=
  fun i ↦ ⟨opp i.val, by rw [hg, i.property, neg_zero]⟩

include ho in
theorem orthogonalZeroOpposite_involutive :
    Function.Involutive (orthogonalZeroOpposite opp g hg) := by
  intro i
  exact Subtype.ext (ho i.val)

local notation "G" => orthogonalRealGradingElement opp ho g hg
local notation "R" => orthogonalResidualLevi opp ho g hg
local notation "Z" => OrthogonalZeroIndex g
local notation "LZ" => skewAdjointMatricesLieSubalgebra
  (orthogonalPairingMatrix (orthogonalZeroOpposite opp g hg))

theorem orthogonalResidual_matrix_mul (X Y : R) (i j : Z) :
    (X.val.val.val * Y.val.val.val) i.val j.val =
      (X.val.val.val.submatrix (fun k : Z ↦ k.val) (fun k : Z ↦ k.val) *
        Y.val.val.val.submatrix (fun k : Z ↦ k.val) (fun k : Z ↦ k.val)) i j := by
  classical
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  let s := Finset.univ.filter (fun k : J ↦ g k = 0)
  have he : (∑ k ∈ s, X.val.val.val i.val k * Y.val.val.val k j.val) =
      ∑ k : Z, X.val.val.val i.val k.val * Y.val.val.val k.val j.val :=
    Finset.sum_subtype s (by intro k; simp [s]) _
  rw [← he]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have hk' : g k ≠ 0 := by simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hk
  rw [X.property i.val k (Or.inr hk'), zero_mul]

/-- Restriction of entries to the zero index subset is a Lie homomorphism. -/
def orthogonalResidualCompression : R →ₗ⁅ℂ⁆ LZ where
  toFun X := ⟨X.val.val.val.submatrix (fun k : Z ↦ k.val) (fun k : Z ↦ k.val),
    (mem_orthogonalPairingLieAlgebra_iff (orthogonalZeroOpposite opp g hg)
      (orthogonalZeroOpposite_involutive opp ho g hg) _).mpr (by
      intro i j
      exact (mem_orthogonalPairingLieAlgebra_iff opp ho _).mp X.val.val.property i.val j.val)⟩
  map_add' X Y := by apply Subtype.ext; ext i j; rfl
  map_smul' c X := by apply Subtype.ext; ext i j; rfl
  map_lie' {X Y} := by
    apply Subtype.ext
    ext i j
    change (X.val.val.val * Y.val.val.val - Y.val.val.val * X.val.val.val) i.val j.val =
      (X.val.val.val.submatrix (fun k : Z ↦ k.val) (fun k : Z ↦ k.val) *
        Y.val.val.val.submatrix (fun k : Z ↦ k.val) (fun k : Z ↦ k.val) -
        Y.val.val.val.submatrix (fun k : Z ↦ k.val) (fun k : Z ↦ k.val) *
        X.val.val.val.submatrix (fun k : Z ↦ k.val) (fun k : Z ↦ k.val)) i j
    simp only [Matrix.sub_apply, orthogonalResidual_matrix_mul]

theorem orthogonalResidualCompression_injective :
    Function.Injective (orthogonalResidualCompression opp ho g hg) := by
  intro X Y he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  by_cases hi : g i = 0
  · by_cases hj : g j = 0
    · exact congrArg (fun A : LZ ↦ A.val (⟨i, hi⟩ : Z) (⟨j, hj⟩ : Z)) he
    · rw [X.property i j (Or.inr hj), Y.property i j (Or.inr hj)]
  · rw [X.property i j (Or.inl hi), Y.property i j (Or.inl hi)]

theorem orthogonalResidualCompression_surjective :
    Function.Surjective (orthogonalResidualCompression opp ho g hg) := by
  classical
  intro A
  let M : Matrix J J ℂ := fun i j ↦
    if hi : g i = 0 then if hj : g j = 0 then A.val ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hMzero : ∀ i j, g i ≠ 0 ∨ g j ≠ 0 → M i j = 0 := by
    intro i j hij
    rcases hij with hi | hj
    · simp [M, hi]
    · by_cases hi : g i = 0 <;> simp [M, hi, hj]
  have hM : M ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp) := by
    apply (mem_orthogonalPairingLieAlgebra_iff opp ho M).mpr
    intro i j
    have hop (k : J) : g (opp k) = 0 ↔ g k = 0 := by rw [hg, neg_eq_zero]
    by_cases hi : g i = 0
    · by_cases hj : g j = 0
      · simpa only [M, hop, hi, hj, dif_pos, orthogonalZeroOpposite] using
          (mem_orthogonalPairingLieAlgebra_iff (orthogonalZeroOpposite opp g hg)
            (orthogonalZeroOpposite_involutive opp ho g hg) _).mp A.property
            (⟨i, hi⟩ : Z) (⟨j, hj⟩ : Z)
      · simp [M, hop, hi, hj]
    · simp [M, hop, hi]
  let X := (⟨M, hM⟩ : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
  have hX : X ∈ gradingCentralizer G := by
    change ⁅G, X⁆ = 0
    apply Subtype.ext
    ext i j
    change (Matrix.diagonal (fun k ↦ (g k : ℂ)) * M -
      M * Matrix.diagonal (fun k ↦ (g k : ℂ))) i j = 0
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : g i = 0
    · by_cases hj : g j = 0
      · simp [hi, hj]
      · rw [hMzero i j (Or.inr hj)]
        simp
    · rw [hMzero i j (Or.inl hi)]
      simp
  let Y : R := ⟨⟨X, hX⟩, hMzero⟩
  refine ⟨Y, ?_⟩
  apply Subtype.ext
  ext i j
  change M i.val j.val = A.val i j
  simp [M, i.property, j.property]

def orthogonalResidualLieEquiv : R ≃ₗ⁅ℂ⁆ LZ :=
  LieEquiv.ofBijective (orthogonalResidualCompression opp ho g hg)
    ⟨orthogonalResidualCompression_injective opp ho g hg,
      orthogonalResidualCompression_surjective opp ho g hg⟩

theorem orthogonalResidualLieEquiv_apply (X : R) (i j : Z) :
    (orthogonalResidualLieEquiv opp ho g hg X).val i j = X.val.val.val i.val j.val := rfl

theorem orthogonalResidualLieEquiv_symm_apply (A : LZ) (i j : Z) :
    ((orthogonalResidualLieEquiv opp ho g hg).symm A).val.val.val i.val j.val = A.val i j := by
  have he := congrArg (fun B : LZ ↦ B.val i j)
    ((orthogonalResidualLieEquiv opp ho g hg).apply_symm_apply A)
  exact he

end ClassicalFPP.SectionSix
