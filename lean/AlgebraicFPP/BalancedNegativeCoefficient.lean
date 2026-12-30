import SharedGK.Modules.Basic
import AlgebraicFPP.BalancedEvaluatedTransitions
import AlgebraicFPP.BalancedMatrixForm
import AlgebraicFPP.BalancedTracePairing

/-! A negative coefficient under the two triangular evaluation identities. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

open UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "J" => Fin n
local notation "Family" => Fin n → Fin n → V
local notation "Operators" => Fin n → Fin n → Module.End ℂ V
variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

variable {B C P Q : Fin n → Fin n → Module.End ℂ V} {p q : ℂ} {f : V →ₗ[ℝ] ℝ}
  {x : Fin n → ℝ} {a : ℝ} {D : Submodule ℂ V}

/-- The negative vector is a coefficient of a family transforming by
the standard representation on one row and the dual on the other,
tensored with the starting character. -/
theorem negative_matrix_coefficient {i : Fin n}
    (h : Boundary x i) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hb : Relations B P Q) (hc : Relations C Q P)
    (hB : ∀ i j, ∀ v ∈ D, B i j v ∈ D) (hC : ∀ i j, ∀ v ∈ D, C i j v ∈ D)
    (h₁ : Evaluation B P Q p f x a) (h₂ : Evaluation C Q P q f x (1 - a))
    (v : V) (hd : v ∈ D) (hp : Scalar P p v) (hq : Scalar Q q v) (ho : f v = 1)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, H v w = H w v) (hv : 0 < H v v)
    (had : ∀ i j u w, H (B i j u) w = -H u (C j i w))
    (ht : ∀ w ∈ D, Scalar P p w → Scalar Q q w → H v w = H v v * f w) :
    ∃ t : Family, WithLeft Q q t 0 ∧ WithoutLeft P p t t ∧
      (∀ i j, t i j ∈ D) ∧ ∃ i j, H (t i j) (t i j) < 0 := by
  let R := (families P Q p q D).restrictScalars ℝ
  let T := ((contract C).comp (contract B)).restrictScalars ℝ
  have hT : ∀ u ∈ R, T u ∈ R := fun _ hu ↦ twice_mem hb hc hB hC hu
  have he : ∀ u ∈ R, diagonal f (T u) = step x a (diagonal f u) :=
    fun _ hu ↦ evaluated_twice h₁ h₂ hb hu
  have ht' (u) (hu : u ∈ R) :
      matrixForm H (initial n v) u = H v v * total (diagonal f u) := by
    obtain ⟨h₃,h₄,h₅⟩ := trace_scalar (show u ∈ families P Q p q D from hu)
    rw [matrixForm_initial,ht _ h₅ h₃ h₄,map_sum]
    rfl
  obtain ⟨u,hu,hu'⟩ := h.positive_pairing ha ha' R T hT (diagonal f) he
    (matrixForm H) (matrixForm_symm hs) (matrixForm_twice hs had)
    (initial n v) (initial_mem hp hq hd) (diagonal_initial ho) (H v v) hv ht'
  have ha₁ := matrixForm_adjoint had u (contract B u)
  have hn : matrixForm H (contract B u) (contract B u) < 0 :=
    ha₁.trans_lt (neg_neg_of_pos hu')
  have hf : u ∈ families P Q p q D := hu
  obtain ⟨hl,hr⟩ := contracted_covariance hb hf
  refine ⟨contract B u,hl,hr,contract_mem B hB hf.2.2,?_⟩
  by_contra! h'
  rw [matrixForm_apply] at hn
  exact hn.not_ge (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ h' i j)

end BalancedTrace

end ClassicalFPP
