import ClassicalFPP.SectionFourLemma47RationalCompactProduct
import ClassicalFPP.MatrixDiagonalCentralizerSupport
import Mathlib.RingTheory.Bialgebra.Equiv

noncomputable section

open Matrix WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

local notation "I" => Fin n ⊕ Fin n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" d => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d)
local notation "r" d => lemma47SplitCompactComplexRestriction d
local notation "w" d => OrdinaryInduction.splitDiagonalWeights (R := ℝ) d

/-- Refinement of the signed eigenspace partition induces the actual
algebraic compact inclusion into the coarser stabilizer. Its composition
with the coarse inclusion into the original compact group is the fine
inclusion. -/
theorem exists_lemma47SplitCompactRefinement
    (x y : Fin n → ℝ)
    (href : ∀ i j : I, (w x) i = (w x) j → (w y) i = (w y) j) :
    ∃ q : (B y) →ₐc[ℂ] (B x), q.comp (r y) = r x :=
  exists_lemma47SplitCompactRestriction_of_refinement x y href

section ProductAxes

variable {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (F : J → Type) [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
  (e : Z ⊕ Sigma F ≃ Fin n) (d t : J → ℝ)

/-- A signed wall obtained by varying the block grades retains the fine
compact stabilizer whenever the original block grades are positive and
distinct. This also applies to the intermediate moving Levi. -/
theorem exists_lemma47SplitCompactBlockRefinement (hd : ∀ j, 0 < d j)
    (he : Function.Injective d) :
    ∃ q : (B (lemma47SplitAxis F e t)) →ₐc[ℂ] (B (lemma47SplitAxis F e d)),
      q.comp (r (lemma47SplitAxis F e t)) = r (lemma47SplitAxis F e d) := by
  apply exists_lemma47SplitCompactRefinement
  have haxis (a : J → ℝ) (u : Z ⊕ Sigma F) :
      lemma47SplitAxis F e a (e u) =
        Sum.elim (fun _ : Z ↦ (0 : ℝ)) (fun x : Sigma F ↦ a x.1) u :=
    congrArg _ (e.symm_apply_apply u)
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    obtain ⟨i, rfl⟩ := e.surjective i <;> obtain ⟨j, rfl⟩ := e.surjective j <;>
    rcases i with i | i <;> rcases j with j | j <;>
    simp only [OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl, Sum.elim_inr,
      Algebra.algebraMap_self_apply, haxis, neg_zero]
  all_goals first
    | exact fun h ↦ congrArg t (he h)
    | exact fun h ↦ congrArg (fun x ↦ -t x) (he (neg_injective h))
    | exact fun h ↦ False.elim (by linarith [hd i.1, hd j.1])
    | exact fun h ↦ False.elim (by linarith [hd i.1])
    | exact fun h ↦ False.elim (by linarith [hd j.1])
    | exact id

end ProductAxes

/-- Equality of signed eigenspace partitions identifies the two
compact coordinate Hopf algebras over the original compact group. -/
theorem exists_lemma47SplitCompactEquiv_of_same_partition (x y : Fin n → ℝ)
    (h : ∀ i j : I, (w x) i = (w x) j ↔ (w y) i = (w y) j) :
    ∃ e : (B x) ≃ₐc[ℂ] (B y), (e : (B x) →ₐc[ℂ] (B y)).comp (r x) = r y :=
  exists_lemma47SplitCompactEquiv_of_same_blocks x y h

/-- The same signed partition gives the same Levi Lie subalgebra of
the original complexified symplectic Lie algebra. -/
theorem lemma47SplitLeviLie_eq_of_same_partition (x y : Fin n → ℝ)
    (h : ∀ i j : I, (w x) i = (w x) j ↔ (w y) i = (w y) j) :
    lemma47OriginalSplitLeviLie n x = lemma47OriginalSplitLeviLie n y := by
  ext X
  change symplecticComplexification X ∈ lemma47SplitLeviMatrixLie x ↔
    symplecticComplexification X ∈ lemma47SplitLeviMatrixLie y
  rw [mem_lemma47SplitLeviMatrixLie, mem_lemma47SplitLeviMatrixLie]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr (not_congr (h i j)) Iff.rfl

end ClassicalFPP.SectionFour