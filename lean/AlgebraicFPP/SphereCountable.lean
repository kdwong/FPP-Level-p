import SharedGK.Modules.Basic
import AlgebraicFPP.WeightTangent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! Countability of the simultaneous Casimir spectrum using matrix coefficients. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

open Cardinal Submodule Langlands.LinearAlgebraicGroups RationalComodule TauCeti.Comodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]

private theorem countable_closure (s : Finset A) :
    (Submonoid.closure (s : Set A) : Set A).Countable := by
  let f : List ↥s → A := fun l ↦ (l.map Subtype.val).prod
  refine (Set.countable_range f).mono ?_
  intro x hx
  change x ∈ Submonoid.closure (s : Set A) at hx
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact ⟨[⟨y,hy⟩], by simp [f]⟩
  | one => exact ⟨[],rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨l,rfl⟩ := hy
    obtain ⟨m,rfl⟩ := hz
    exact ⟨l++m,by simp [f]⟩

theorem coordinate_rank [Algebra.FiniteType ℂ A] : Module.rank ℂ A ≤ ℵ₀ := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let S := (Submonoid.closure (s : Set A) : Set A)
  have hS : Submodule.span ℂ S = ⊤ := by
    unfold S
    rw [← Algebra.adjoin_eq_span,hs]
    rfl
  have h := (rank_span_le (R := ℂ) S).trans
    (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr (countable_closure s)))
  exact (show Module.rank ℂ A = Module.rank ℂ (Submodule.span ℂ S) by rw [hS,rank_top]).le.trans h

def eigenvalues (T : End ℂ A) : Set ℂ := {z | ∃ x : A, T.HasEigenvector z x}

theorem eigenvalues_countable [Algebra.FiniteType ℂ A] (T : End ℂ A) :
    (eigenvalues T).Countable := by
  have h (z : eigenvalues T) : ∃ x : A, T.HasEigenvector z.val x := z.property
  choose v hv using h
  exact Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp
    ((T.eigenvectors_linearIndependent _ v hv).cardinal_le_rank.trans coordinate_rank))

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]

theorem eigenvalue_of_coefficients (T : End ℂ A) (S : End ℂ V)
    (h : ∀ (φ : Module.Dual ℂ V) (v : V),
      matrixCoefficientHom (B := A) φ (S v) = T (matrixCoefficientHom (B := A) φ v))
    (z : ℂ) (v : V) (hv : S v = z • v) (hn : v ≠ 0) : z ∈ eigenvalues T := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  let f := matrixCoefficientHom (B := A) φ
  refine ⟨f v, Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · exact (h φ v).symm.trans (by rw [hv,map_smul])
  · intro he
    have hc : Coalgebra.counit (R := ℂ) (f v) = φ v := counit_matrixCoefficient φ v
    rw [he,map_zero] at hc
    exact hφ hc.symm

end ClassicalFPP.OrdinaryInduction.Angular.Sphere
