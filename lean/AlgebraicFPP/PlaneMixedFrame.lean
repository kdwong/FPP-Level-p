import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureCentralizers
import AlgebraicFPP.PlaneSignatureDecomposition
import AlgebraicFPP.PlaneSignedAxes
import AlgebraicFPP.PlaneFourColumns

/-! Choice of the ordered real axes for the two rows of a mixed signature. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.OrthogonalAxes
open SectionSix SectionSeven SectionSeven.Axes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E I : Type}

def signedRowAxis (E : Type) (p : I → Bool) : I × Bool ↪ CompactRowIndex E I where
  toFun w := .inr (if w.2 = p w.1 then .inl w.1 else .inr w.1)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have he := Sum.inr.inj h
    dsimp only at he
    have e : i = j := by
      split at he <;> split at he <;> simp_all
    subst j
    cases a <;> cases b <;> cases hp : p i <;> simp_all

variable {r b : ℕ} (fit : r ≤ b) (o : PlaneSigns r b 0 1)
local notation "L" => CompactRowIndex (Fin 0) (Fin r)
local notation "R" => CompactRowIndex (Fin 1) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)
abbrev pairedTop (o : PlaneSigns r b 0 1) := signedRowAxis (Fin 0) o.top.flip
def pairedBottom (fit : r ≤ b) (o : PlaneSigns r b 0 1) : Fin r × Bool ↪ R :=
  (Function.Embedding.prodMap (Fin.castLEEmb fit) (Function.Embedding.refl Bool)).trans
    (signedRowAxis (Fin 1) o.bottom.flip)

def pairedRows : PairedLines (Fin r × Bool) (J) where
  u := ⟨fun w ↦ .inl (pairedTop o w),fun _ _ e ↦ (pairedTop o).injective (Sum.inl.inj e)⟩
  v := ⟨fun w ↦ .inr (pairedBottom fit o w),fun _ _ e ↦ (pairedBottom fit o).injective (Sum.inr.inj e)⟩
  disjoint := by intros; simp

theorem paired_frame :
    ∃ n c : ℕ, ∃ (f : RealFrame (L) (R) n c)
      (u : Fin r × Bool ↪ Fin n) (v : Fin r × Bool ↪ Fin c),
      lines f u v = pairedRows fit o := by
  let l := Fintype.equivFin (L)
  let t := Fintype.equivFin (R)
  refine ⟨_,_,.first l.symm t.symm,(pairedTop o).trans l.toEmbedding,
    (pairedBottom fit o).trans t.toEmbedding,?_⟩
  simp [lines,pairedRows,RealFrame.axis,Function.Embedding.ext_iff]

#print axioms paired_frame
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
