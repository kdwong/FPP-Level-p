import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalNormalMatrix
import AlgebraicFPP.PrincipalEvenMatching

/-! Choice of the signs of the mutually orthogonal Cartan planes. -/
noncomputable section
open Module Matrix
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 410000

namespace ClassicalFPP.SectionSix.AxisOrder
open SectionSeven.Axes

variable {L R : Type} [DecidableEq L] [DecidableEq R]
local notation "J" => L ⊕ R

theorem normalize_neg (X : Matrix (J) (J) ℂ) :
    normalized (-X) = -normalized X := by
  ext i j
  simp [normalized]

theorem positive_pairs {V : Type} [AddCommGroup V] [Module ℂ V] {c : ℕ}
    (ξ : Dual ℂ V) (A : V → Matrix (J) (J) ℂ) (ha : ∀ v, A (-v) = -A v)
    (u : Fin c ⊕ Fin c ↪ (J)) (x : Fin c → ℝ)
    (h : ∀ i, ∃ H, ((ξ H).re : ℂ) = ξ H ∧ |(ξ H).re| = x i ∧
      normalized (A H) = Complex.I • skewUnit (u (.inl i)) (u (.inr i))) :
    ∃ e : Fin c ⊕ Fin c ↪ (J), ∀ i, ∃ H, ξ H = (x i : ℂ) ∧
      normalized (A H) = Complex.I • skewUnit (e (.inl i)) (e (.inr i)) := by
  choose v hr hx he using h
  let s := fun i ↦ decide ((ξ (v i)).re < 0)
  refine ⟨(pairChange s).toEmbedding.trans u,fun i ↦ ?_⟩
  by_cases hn : (ξ (v i)).re < 0
  · refine ⟨-v i,?_,?_⟩
    · rw [map_neg,← hx,abs_of_neg hn,Complex.ofReal_neg,hr]
    rw [ha,normalize_neg,he,← smul_neg,skewUnit,neg_sub]
    simp [s,pairChange,hn,skewUnit]
  refine ⟨v i,?_,?_⟩
  · rw [← hx,abs_of_nonneg (not_lt.mp hn),hr]
  simpa [s,pairChange,hn] using he i

theorem transport_skew (p : Equiv.Perm (J)) (i j : J) :
    (Complex.I • skewUnit (p i) (p j)).submatrix p p = Complex.I • skewUnit i j := by
  ext a b
  simp [skewUnit,Matrix.submatrix_apply,Matrix.single_apply,p.injective.eq_iff]

#print axioms positive_pairs
#print axioms transport_skew
end ClassicalFPP.SectionSix.AxisOrder
