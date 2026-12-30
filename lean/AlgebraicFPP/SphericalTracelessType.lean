import AlgebraicFPP.SphericalMatrixAdjoint
import ClassicalFPP.SphericalActiveScalarDiagonal
import ClassicalFPP.SectionNineDiagonal

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I


namespace CompactInduction
open ActiveBlock
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
local notation "Small" => Matrix T T ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ
variable (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

theorem scalarBlocks_coroot (i : Fin n) :
    scalarBlocks T (fun j ↦ ((SectionNine.coroot i).val j : ℂ)) = direction T i := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [direction,scalarBlocks,axis,SectionNine.coroot]
    split_ifs <;> norm_num
  · simp [direction,scalarBlocks,axis,Matrix.diagonal_apply,h]

theorem scalarBlocks_traceless (v : Diagonal n) :
    Matrix.trace (scalarBlocks T (fun j ↦ (v.val j : ℂ))) = 0 := by
  have hv : (∑ j, v.val j) = 0 := v.property
  rw [scalarBlocks_trace,← Complex.ofReal_sum,hv,Complex.ofReal_zero,mul_zero]

/-- The diagonal vectors and the full orbit of each elementary difference
are contained in the traceless self-adjoint compact type. -/
theorem traceless_type
    (ρ : Matrix T T ℂ → Matrix T T ℂ)
    (h₀ : ρ 0 = 0) (hc : ∀ z : ℂ, ρ (z • 1) = z • 1)
    (Y : (Fin τ.dim → ℂ) →ₗ[ℂ] l)
    (hY : ∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w))
    (hW : ∀ X : Full, (∃ w, L (Y w) = X) ↔
      X.trace = 0 ∧ ∀ j k, ρ (entry X j k) = entry X k j) :
    (∀ w, Matrix.trace (L (Y w)) = 0) ∧
    (∀ v : Diagonal n, ∃ w, L (Y w) = scalarBlocks T (fun j ↦ (v.val j : ℂ))) ∧
    (∀ (i : Fin n) (k : R.K) a b,
      ρ (entry (matrixAdjoint R L k (direction T i)) a b) =
        entry (matrixAdjoint R L k (direction T i)) b a) := by
  have hdiag (v : Diagonal n) : ∃ w, L (Y w) = scalarBlocks T (fun j ↦ (v.val j : ℂ)) := by
    refine (hW _).mpr ⟨scalarBlocks_traceless v,fun j k ↦ ?_⟩
    rw [scalarBlocks_entry,scalarBlocks_entry]
    by_cases he : j = k
    · subst k
      simp only [if_pos rfl]
      exact hc _
    · simp [he,Ne.symm he,h₀]
  refine ⟨fun w ↦ ((hW _).mp ⟨w,rfl⟩).1,hdiag,?_⟩
  intro i k
  obtain ⟨w,hw⟩ := hdiag (SectionNine.coroot i)
  rw [scalarBlocks_coroot] at hw
  rw [← hw,matrixAdjoint_image,hY]
  exact ((hW _).mp ⟨_,rfl⟩).2

end CompactInduction
end SectionNine
end ClassicalFPP
