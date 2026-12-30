import AlgebraicFPP.Symplectic.QuaternionicPointMatrix
import ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation

/-! Recovering the compact coordinate morphism from the defining matrix. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)
local notation "K[" a "," b "]" => quaternionicCompactProductCoordinateAlgebra a b
local notation "R[" a "," b "]" => ℂ ⊗[ℝ] (K[a,b])
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance
open WithConv RationalComodule Langlands.ClassicalAndExceptionalGroups
local notation "L[" a "]" => quaternionicCompactCoordinateAlgebra a
local notation "F[" a "," b "]" => quaternionicCompactProductMatrix a b
local notation "k[" a "," b "]" => quaternionicCompactProductPoints a b
local notation "T[" a "," b "]" => WithConv ((R[a,b]) →ₐ[ℂ] ℂ)
local notation "π[" a "," b "]" => productPointEquiv L[a] L[b]
local notation "O[" a "," b "]" => quaternionicCompactBlockCoordinates (Fin a) (Fin b)
local notation "δ[" a "," b "]" => CoordinateConjugation.complexification (K[a,b])

namespace CompactMatrices

theorem off_blocks {X : M[p,q,ℂ]} (h : preserves X) :
    (O[p,q] X).toBlocks₁₂ = 0 ∧ (O[p,q] X).toBlocks₂₁ = 0 := by
  have hh := (central_diagonal (Sum.elim (fun i ↦ ((ε[p,q]) i : ℂ))
    (fun i ↦ ((ε[p,q]) i : ℂ))) X).mp h.2
  constructor
  · ext (i|i) (j|j)
    · exact hh (.inl (.inl i)) (.inl (.inr j)) (by norm_num [signaturePlaneSign])
    · exact hh (.inl (.inl i)) (.inr (.inr j)) (by norm_num [signaturePlaneSign])
    · exact hh (.inr (.inl i)) (.inl (.inr j)) (by norm_num [signaturePlaneSign])
    · exact hh (.inr (.inl i)) (.inr (.inr j)) (by norm_num [signaturePlaneSign])
  · ext (i|i) (j|j)
    · exact hh (.inl (.inr i)) (.inl (.inl j)) (by norm_num [signaturePlaneSign])
    · exact hh (.inl (.inr i)) (.inr (.inl j)) (by norm_num [signaturePlaneSign])
    · exact hh (.inr (.inr i)) (.inl (.inl j)) (by norm_num [signaturePlaneSign])
    · exact hh (.inr (.inr i)) (.inr (.inl j)) (by norm_num [signaturePlaneSign])

variable {S : Type} [CommRing S] [Algebra ℂ S]
  (hS : AlgebraicPointsSeparate S)

include hS in
theorem symplectic_of_points {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix (I ⊕ I) (I ⊕ I) S)
    (h : ∀ k : S →ₐ[ℂ] ℂ, X.map k ∈ Matrix.symplecticGroup I ℂ) :
    X ∈ Matrix.symplecticGroup I S := by
  apply SymplecticGroup.mem_iff'.mpr
  ext i j
  apply hS
  intro k
  have he : (X.transpose * Matrix.J I S * X).map k.toRingHom = (Matrix.J I S).map k.toRingHom := by
    rw [Matrix.map_mul (f := k.toRingHom),Matrix.map_mul (f := k.toRingHom),
      Matrix.transpose_map,Matrix.map_J]
    exact SymplecticGroup.mem_iff'.mp (h k)
  exact congrFun (congrFun he i) j

include hS in
/-- It suffices to verify the symplectic and signature equations at
complex points of the target. This applies to every reduced quotient
of finite type used to describe a compact Levi. -/
theorem eval_of_points (X : M[p,q,S])
    (h : ∀ k : S →ₐ[ℂ] ℂ, preserves (X.map k)) :
    ∃ f : (R[p,q]) →ₐ[ℂ] S, (F[p,q]).map f = X := by
  let E := quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
  let Y := E X
  have h₁ : Y.toBlocks₁₂ = 0 := by
    ext i j
    apply hS
    intro k
    rw [Matrix.zero_apply,map_zero]
    exact congrFun (congrFun (off_blocks (h k)).1 i) j
  have h₂ : Y.toBlocks₂₁ = 0 := by
    ext i j
    apply hS
    intro k
    rw [Matrix.zero_apply,map_zero]
    exact congrFun (congrFun (off_blocks (h k)).2 i) j
  have hY : fromBlocks Y.toBlocks₁₁ 0 0 Y.toBlocks₂₂ = Y := by
    simpa only [h₁,h₂] using Matrix.fromBlocks_toBlocks Y
  have hm : E.symm (fromBlocks Y.toBlocks₁₁ 0 0 Y.toBlocks₂₂) ∈
      Matrix.symplecticGroup (I[p,q]) S := by
    rw [hY]
    change E.symm (E X) ∈ _
    rw [E.symm_apply_apply]
    exact symplectic_of_points hS X fun k ↦ (h k).1
  obtain ⟨ha,hb⟩ := (symplectic_directSum_mem_iff _ _).mp hm
  let a : Matrix.symplecticGroup (Fin p) S := ⟨_,ha⟩
  let b : Matrix.symplecticGroup (Fin q) S := ⟨_,hb⟩
  refine ⟨quaternionicCompactProductComplexEval p q a b,E.injective ?_⟩
  exact (quaternionicCompactProductComplexEval_blocks p q a b).trans hY

end CompactMatrices
end ClassicalFPP.SectionFive
