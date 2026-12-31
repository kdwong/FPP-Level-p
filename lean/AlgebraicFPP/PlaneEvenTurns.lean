import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOddTurns
import AlgebraicFPP.PlaneRowGenerators

/-! The even rotations and their orientation on each paired plane. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.OrthogonalAxes
open SectionSix SectionSeven SectionSeven.Axes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} (fit : r ≤ b) (o : PlaneSigns r b 0 1)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "g" => SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "mat" => signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
local notation "d" => signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD
local notation "e" => Basis.ofEquivFun (d)



local notation "R" => CompactRowIndex (Fin 1) (Fin b)


local notation "L" => CompactRowIndex (Fin 0) (Fin r)

theorem odd_unchanged (i : Fin b) :
    signedAxes (e) o (.inr i) = (e) (.inr i) := by
  have ht : o.bottom.flip i ≠ true := fun h ↦ absurd (o.bottom.terminal i h).1 (by decide)
  simp [signedAxes,SpinTorus.orientedBasis_apply,axisFlips,ht]

theorem even_turn_matrix (i : Fin r) :
    (mat) (D.h.incl (signedAxes (e) o (.inl i))).val =
      Complex.I • skewUnit ((pairedRows fit o).u (i,true)) ((pairedRows fit o).u (i,false)) := by
  have h := paired_matrix fit o P hθ D hD i
  have he := odd_turn_matrix P hθ D hD (Fin.castLE fit i)
  have hk : o.bottom.flip (Fin.castLE fit i) ≠ true :=
    fun h ↦ absurd (o.bottom.terminal _ h).1 (by decide)
  have ho : (mat) (D.h.incl ((e) (.inr (Fin.castLE fit i)))).val =
      Complex.I • skewUnit ((pairedRows fit o).v (i,true)) ((pairedRows fit o).v (i,false)) := by
    rw [he]
    simp [pairedRows,pairedBottom,signedRowAxis,hk,oddEntry,Function.Embedding.prodMap]
  simp only [pairedPlane,odd_unchanged,map_add,
    PairedLines.circle,smul_add] at h
  change (mat) ((D.h.incl (signedAxes (e) o (.inl i))).val + (D.h.incl ((e) (.inr (Fin.castLE fit i)))).val) = _ at h
  rw [map_add,ho] at h
  exact add_right_cancel h

include hθ in
theorem even_turns [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))] :
    ∃ N : L → L → P.k, ∀ i j, (mat) (N i j).val = skewUnit (.inl j) (.inl i) := by
  have hk (i j : L) := signature_skewUnit_tangent P hθ
    (i := .inl j) (j := .inl i) rfl
  choose T hT using hk
  refine ⟨fun i j ↦ P.compactTangentEquiv.symm (T i j),fun i j ↦ ?_⟩
  rw [← P.compactTangentEquiv_inclusion,P.compactTangentEquiv.apply_symm_apply]
  exact hT i j

end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
