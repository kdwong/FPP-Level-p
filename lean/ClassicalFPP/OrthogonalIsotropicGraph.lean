import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Matrix
open scoped BigOperators

namespace ClassicalFPP.OrthogonalIsotropicGraph

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)
local notation "E[" I "," K "]" => (I ⊕ (I ⊕ K) → ℝ)

/-- The graph pairs the positive coordinates with the first negative coordinates. -/
def diagonalEmbedding : (T → ℝ) →ₗ[ℝ] E[T,J] where
  toFun u := Sum.elim u (Sum.elim u 0)
  map_add' u v := by funext a; rcases a with a | (a | a) <;> simp
  map_smul' r u := by funext a; rcases a with a | (a | a) <;> simp

theorem diagonalEmbedding_injective :
    Function.Injective (diagonalEmbedding (T := T) (J := J)) := by
  intro u v huv
  funext a
  exact congrArg (fun x : E[T,J] ↦ x (.inl a)) huv

/-- The coordinate isotropic subspace in signature `(card T, card T + card J)`. -/
def isotropicGraph : Submodule ℝ E[T,J] := (diagonalEmbedding (T := T) (J := J)).range

theorem mem_isotropicGraph_iff (x : E[T,J]) :
    x ∈ isotropicGraph ↔
      (∀ a : T, x (.inr (.inl a)) = x (.inl a)) ∧
        ∀ a : J, x (.inr (.inr a)) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨hT, hJ⟩
    refine ⟨fun a ↦ x (.inl a), ?_⟩
    funext a
    rcases a with a | (a | a)
    · rfl
    · exact (hT a).symm
    · exact (hJ a).symm

/-- The original diagonal form with positive first block and negative second block. -/
def signatureForm : QuadraticForm ℝ E[T,J] :=
  QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : T ↦ (1 : ℝ)) (fun _ : T ⊕ J ↦ (-1 : ℝ)))

theorem signatureForm_diagonalEmbedding (u : T → ℝ) :
    signatureForm (diagonalEmbedding (J := J) u) = 0 := by
  simp [signatureForm, diagonalEmbedding, QuadraticMap.weightedSumSquares_apply,
    Fintype.sum_sum_type, smul_eq_mul, Finset.sum_neg_distrib]

theorem isotropicGraph_isotropic (x : E[T,J]) (hx : x ∈ isotropicGraph) :
    signatureForm x = 0 := by
  obtain ⟨u, rfl⟩ := hx
  exact signatureForm_diagonalEmbedding u

theorem isotropicGraph_finrank :
    Module.finrank ℝ (isotropicGraph (T := T) (J := J)) = Fintype.card T := by
  change Module.finrank ℝ (diagonalEmbedding (T := T) (J := J)).range = _
  rw [LinearMap.finrank_range_of_inj diagonalEmbedding_injective, Module.finrank_pi]

/-- The negative block carries the same plane action and the full residual orthogonal action. -/
def diagonalBlock : (SO[T] × SO[J]) →* SO[T ⊕ J] where
  toFun g := ⟨Matrix.fromBlocks g.1.val 0 0 g.2.val, by
    obtain ⟨hA, hdA⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.1.property
    obtain ⟨hR, hdR⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.2.property
    have hA' := (Matrix.mem_orthogonalGroup_iff T ℝ).mp hA
    have hR' := (Matrix.mem_orthogonalGroup_iff J ℝ).mp hR
    apply Matrix.mem_specialOrthogonalGroup_iff.mpr
    constructor
    · apply (Matrix.mem_orthogonalGroup_iff (T ⊕ J) ℝ).mpr
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        hA', hR', Matrix.fromBlocks_one]
    · simp [Matrix.det_fromBlocks_zero₂₁, hdA, hdR]⟩
  map_one' := by apply Subtype.ext; simp [Matrix.fromBlocks_one]
  map_mul' g h := by apply Subtype.ext; simp [Matrix.fromBlocks_multiply]

/-- The compact subgroup acting simultaneously on the paired planes. -/
def compactInclusion : (SO[T] × SO[J]) →* (SO[T] × SO[T ⊕ J]) :=
  (MonoidHom.fst SO[T] SO[J]).prod diagonalBlock

theorem compactInclusion_injective :
    Function.Injective (compactInclusion (T := T) (J := J)) := by
  intro g h he
  apply Prod.ext
  · simpa [compactInclusion] using congrArg (fun k : SO[T] × SO[T ⊕ J] ↦ k.1) he
  · apply Subtype.ext
    have hR := congrArg (fun k : SO[T] × SO[T ⊕ J] ↦ k.2.val.toBlocks₂₂) he
    simpa [compactInclusion, diagonalBlock] using hR

/-- The compact action in the original positive and negative coordinate summands. -/
def compactAction (g : SO[T] × SO[T ⊕ J]) : Module.End ℝ E[T,J] :=
  (Matrix.fromBlocks g.1.val 0 0 g.2.val).mulVecLin

theorem compactInclusion_diagonalEmbedding (g : SO[T] × SO[J]) (u : T → ℝ) :
    compactAction (compactInclusion g) (diagonalEmbedding u) =
      diagonalEmbedding (g.1.val *ᵥ u) := by
  have hz : g.2.val *ᵥ (fun _ : J ↦ (0 : ℝ)) = (0 : J → ℝ) :=
    Matrix.mulVec_zero _
  simpa [compactAction, compactInclusion, diagonalBlock, diagonalEmbedding,
    Matrix.fromBlocks_mulVec, Function.comp_def] using
    congrArg (fun w : J → ℝ ↦ Sum.elim (g.1.val *ᵥ u)
      (Sum.elim (g.1.val *ᵥ u) w)) hz

theorem compactInclusion_preserves_isotropicGraph
    (g : SO[T] × SO[J]) (x : E[T,J]) (hx : x ∈ isotropicGraph) :
    compactAction (compactInclusion g) x ∈ isotropicGraph := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨g.1.val *ᵥ u, (compactInclusion_diagonalEmbedding g u).symm⟩

end ClassicalFPP.OrthogonalIsotropicGraph
