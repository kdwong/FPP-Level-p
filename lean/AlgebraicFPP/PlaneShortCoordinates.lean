import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneVisibleMatrices
import AlgebraicFPP.PlaneEvenTurns
import AlgebraicFPP.PlaneActualFrame
import AlgebraicFPP.PlaneWallOrientations
import AlgebraicFPP.PlanePrefixNorm
import AlgebraicFPP.PlaneSplitDirection
import ClassicalFPP.SectionSixOriginalFullBasis

/-! Oriented even planes and the unpaired direction of the odd row. -/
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


open SectionSeven.LeadingTerm
local notation "S" => signedAxes (e) o
local notation "Q₀" => orthogonalSignatureMatrix (Fin 0) (Fin r) (Fin 1) (Fin b)

def allPlanes (o : PlaneSigns r b 0 1) : (Fin r ⊕ Fin b) × Bool ↪ J where
  toFun w := Sum.elim (fun i ↦ .inl (pairedTop o (i,w.2)))
    (fun i ↦ .inr (signedRowAxis (Fin 1) o.bottom.flip (i,w.2))) w.1
  inj' := by
    rintro ⟨(i|i),a⟩ ⟨(j|j),b⟩ h <;> simp at h
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · obtain ⟨rfl,rfl⟩ := h
      rfl

def singleColumn (r b : ℕ) : OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b) :=
  .inr (.inl 0)

theorem free_column (z : (Fin r ⊕ Fin b) × Bool) :
    singleColumn r b ≠ allPlanes o z := by
  rcases z with ⟨(i|i),a⟩ <;> simp [singleColumn,allPlanes,signedRowAxis]

include fit in
theorem all_turns (k : Fin r ⊕ Fin b) :
    (mat) (D.h.incl ((S) k)).val = turn (allPlanes o) k := by
  cases k with
  | inl i => exact even_turn_matrix fit o P hθ D hD i
  | inr i =>
    have hk : o.bottom.flip i ≠ true := fun h ↦ absurd (o.bottom.terminal _ h).1 (by decide)
    rw [odd_unchanged,odd_turn_matrix]
    simp [turn,allPlanes,signedRowAxis,hk,oddEntry]

theorem paired_axis (i : Fin r) :
    (pairedRows fit o).block i =
      LeadingTerm.pair (allPlanes o) (.inl i) (.inr (Fin.castLE fit i)) := by
  rw [PairedLines.block,Fintype.sum_bool,add_comm]
  rfl

include hθ in
theorem lowering_turns [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
    (i : Fin b) :
    ∃ u : Bool → P.k, ∀ a, (mat) (u a).val =
      skewUnit (singleColumn r b) (allPlanes o (.inr i,a)) := by
  obtain ⟨K,hK⟩ := odd_turns P hθ
  exact ⟨fun a ↦ K (signedRowAxis (Fin 1) o.bottom.flip (i,a)) (.inl 0),
    fun a ↦ hK _ _⟩

#print axioms all_turns
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
