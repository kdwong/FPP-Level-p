import ClassicalFPP.SphericalActiveDiagonalFunctional
import ClassicalFPP.SphericalCovariantContraction

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {V K : Type*} [AddCommGroup V] [Module ℂ V]
  (π₀ : K → Module.End ℂ V)
  (e : K → ((Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ) ≃ₗ[ℂ]
              (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ)))
  (φ : Module.Dual ℂ V) (S : Submodule ℂ V)

/-- A column belongs to this subspace if it is the diagonal functional of
a compact-equivariant linear map taking values in $S$. -/
def covariantColumns : Submodule ℂ (I → ℂ) where
  carrier := {c | ∃ F : (Full) →ₗ[ℂ] V, (∀ X, F X ∈ S) ∧
    (∀ k X, π₀ k (F X) = F (e k X)) ∧ ∀ X, φ (F X) = diagonalFunctional T c X}
  zero_mem' := by
    refine ⟨0,fun _ ↦ S.zero_mem,?_,?_⟩
    · intro k X
      exact map_zero (π₀ k)
    · intro X
      simp [diagonalFunctional_apply]
  add_mem' := by
    rintro c d ⟨F,hF,hf,he⟩ ⟨G,hG,hg,hd⟩
    refine ⟨F+G,fun X ↦ S.add_mem (hF X) (hG X),?_,?_⟩
    · intro k X
      rw [LinearMap.add_apply,map_add,hf,hg,LinearMap.add_apply]
    · intro X
      rw [LinearMap.add_apply,map_add,he,hd]
      simp only [diagonalFunctional_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  smul_mem' := by
    rintro z c ⟨F,hF,hf,he⟩
    refine ⟨z • F,fun X ↦ S.smul_mem z (hF X),?_,?_⟩
    · intro k X
      rw [LinearMap.smul_apply,map_smul,hf,LinearMap.smul_apply]
    · intro X
      rw [LinearMap.smul_apply,map_smul,he]
      simp only [diagonalFunctional_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem constant_column (u : V) (hu : u ∈ S)
    (hk : ∀ k, π₀ k u = u) (he : ∀ k X, (e k X).trace = X.trace) (hv : φ u = 1) :
    (fun _ ↦ (1 : ℂ)) ∈ covariantColumns π₀ e φ S := by
  let F : (Full) →ₗ[ℂ] V := (Matrix.traceLinearMap (J) ℂ ℂ).smulRight u
  refine ⟨F,fun X ↦ S.smul_mem (Matrix.trace X) hu,?_,?_⟩
  · intro k X
    change π₀ k (Matrix.trace X • u) = Matrix.trace (e k X) • u
    rw [map_smul,hk,he]
  · intro X
    change φ (Matrix.trace X • u) = _
    rw [map_smul,hv,smul_eq_mul,mul_one,diagonalFunctional_one]

end ClassicalFPP.SectionNine.ActiveBlock
