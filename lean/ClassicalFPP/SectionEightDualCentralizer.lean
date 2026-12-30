import ClassicalFPP.SectionEightAreaCoordinates

/-! The dual exterior square on the same compact centralizer. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- In an orthonormal basis, the contragredient of a unitary matrix
is its entrywise conjugate. -/
def contragredient (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := Uᴴᵀ

theorem contragredient_mul (U V : Matrix ι ι ℂ) :
    contragredient (U * V) = contragredient U * contragredient V := by
  rw [contragredient,conjTranspose_mul,transpose_mul]
  rfl

theorem contragredient_transpose (U : Matrix ι ι ℂ) :
    contragredient Uᵀ = (contragredient U)ᵀ := by
  rw [contragredient,conjTranspose_transpose_eq_transpose_conjTranspose]
  rfl

theorem contragredient_adjoint (U : Matrix ι ι ℂ) :
    contragredient Uᴴ = (contragredient U)ᴴ :=
  (conjTranspose_transpose_eq_transpose_conjTranspose Uᴴ).symm

theorem contragredient_twice (U : Matrix ι ι ℂ) :
    contragredient (contragredient U) = U := by
  ext i j
  simp [contragredient]

theorem contragredient_unitary {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) :
    (contragredient U)ᴴ * contragredient U = 1 := by
  rw [← contragredient_adjoint,← contragredient_mul,hu]
  simp [contragredient]

theorem dual_wedge (U : Matrix ι ι ℂ) (B X : alternating ι) :
    perfect ι (wedge (contragredient U) B) X = perfect ι B (wedge Uᴴ X) :=
  (pairing_wedge Uᴴ B X).symm

variable {r δ : ℕ}
local notation "I" => Index r δ

theorem contragredient_real_area (x : Fin r → ℝ) :
    contragredient (areas δ (fun i ↦ (x i : ℂ))) = areas δ (fun i ↦ (x i : ℂ)) := by
  ext a b
  rcases a with ⟨i,k⟩|i <;> rcases b with ⟨j,l⟩|j <;>
    simp [contragredient,areas,blockDiagonal_apply]
  split
  · fin_cases i <;> fin_cases j <;> simp [J]
  simp

theorem Centralizes.contragredient_mem {U : Matrix I I ℂ} (h : Centralizes U) :
    Centralizes (contragredient U) := by
  intro x
  simpa only [contragredient_mul,contragredient_transpose,contragredient_real_area]
    using congrArg contragredient (h x)

theorem dual_centralizer {K : Type*} (ρ : K → Matrix I I ℂ)
    (hρ : ∀ U, U ∈ Set.range ρ ↔ Uᴴ * U = 1 ∧ Centralizes U) (U : Matrix I I ℂ) :
    U ∈ Set.range (fun k ↦ contragredient (ρ k)) ↔ Uᴴ * U = 1 ∧ Centralizes U := by
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨hu,h⟩ := (hρ _).mp ⟨k,rfl⟩
    exact ⟨contragredient_unitary hu,h.contragredient_mem⟩
  rintro ⟨hu,h⟩
  obtain ⟨k,hk⟩ := (hρ _).mpr ⟨contragredient_unitary hu,h.contragredient_mem⟩
  exact ⟨k,(congrArg contragredient hk).trans (contragredient_twice U)⟩

/-- Transport a character twist of the contragredient action to the
alternating-matrix coordinates used for the ordinary exterior square. -/
theorem dual_twist {K V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : K → Matrix I I ℂ) (χ : K → ℂ) (τ : K → Module.End ℂ V)
    (e : V ≃ₗ[ℂ] Module.Dual ℂ (alternating I))
    (he : ∀ k v X, e (τ k v) X = χ k * e v (wedge (ρ k)ᴴ X)) (k : K) (v : V) :
    (e.trans (perfect I).symm) (τ k v) =
      χ k • wedge (contragredient (ρ k)) ((e.trans (perfect I).symm) v) := by
  apply (perfect I).injective
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,map_smul]
  apply LinearMap.ext
  intro X
  rw [he,LinearMap.smul_apply,smul_eq_mul,dual_wedge,LinearEquiv.apply_symm_apply]

end ClassicalFPP.SectionEight.Areas
