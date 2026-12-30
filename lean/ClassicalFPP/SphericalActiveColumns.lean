import AlgebraicFPP.SphericalBlockTrace
import ClassicalFPP.SphericalMomentsProjection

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


/-- The two active columns in the order preceding the adjacent exchange. -/
def slot (i : Fin n) : T ⊕ T → Fin (n+1) × T :=
  Sum.elim (fun t ↦ (i.castSucc,t)) (fun t ↦ (i.succ,t))

theorem slot_left (i : Fin n) (t : T) : slot i (.inl t) = (i.castSucc,t) := rfl
theorem slot_right (i : Fin n) (t : T) : slot i (.inr t) = (i.succ,t) := rfl

theorem slot_injective (i : Fin n) : Function.Injective (slot (T := T) i) := by
  rintro (a|a) (b|b) h <;>
    simp [slot_left,slot_right,Fin.castSucc_lt_succ.ne,Fin.castSucc_lt_succ.ne.symm] at h ⊢ <;>
    exact h

/-- Compression to two adjacent rows and columns. -/
def compress (i : Fin n) : (Full) →ₗ[ℂ] (PairMat) where
  toFun X := X.submatrix (slot i) (slot i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compress_apply (i : Fin n) (X : Full) (a b : T ⊕ T) :
    compress i X a b = X (slot i a) (slot i b) := rfl

/-- Normalized diagonal traces in all rows of the full matrix. -/
def diagonal : (Full) →ₗ[ℂ] (I → ℂ) where
  toFun X j := (∑ t : T, X (j,t) (j,t)) / (Fintype.card T : ℂ)
  map_add' X Y := by
    ext j
    simp only [Matrix.add_apply,Pi.add_apply,Finset.sum_add_distrib,add_div]
  map_smul' z X := by
    ext j
    simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
      RingHom.id_apply,mul_div_assoc]

theorem diagonal_apply [Nonempty T] (X : Full) : diagonal X = blockAverage X := rfl

theorem upper_trace (i : Fin n) (X : Full) :
    Matrix.trace (compress i X).toBlocks₁₁ / (Fintype.card T : ℂ) =
      diagonal X i.castSucc := rfl

theorem lower_trace (i : Fin n) (X : Full) :
    Matrix.trace (compress i X).toBlocks₂₂ / (Fintype.card T : ℂ) =
      diagonal X i.succ := rfl

theorem sum_traces (i : Fin n) (X : Full) :
    Matrix.trace (compress i X) / (Fintype.card T : ℂ) =
      diagonal X i.castSucc + diagonal X i.succ := by
  rw [← Matrix.fromBlocks_toBlocks (compress i X), SphericalMoments.trace_blocks,
    add_div,upper_trace,lower_trace]
end ClassicalFPP.SectionNine.ActiveBlock
