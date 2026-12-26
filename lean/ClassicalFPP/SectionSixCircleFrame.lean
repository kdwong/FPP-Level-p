import ClassicalFPP.SectionSixAxisForms
import ClassicalFPP.SectionSixDiagonalRotations
import ClassicalFPP.SectionSixCoefficientVectors
import ClassicalFPP.SectionSixColumnDegrees

/-! The simultaneous torus weight bound for the detecting compact type. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open Representation
namespace IntegralDatum
variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}

/-- The weights of a simultaneous eigenbasis of the defining
representation under rotations in mutually orthogonal planes. -/
def definingWeight {ι J : Type} [DecidableEq ι] (p : J ↪ ι) (q : J → ι)
    (a : ι) (i : J) : ℤ := (if p i = a then 1 else 0) - (if q i = a then 1 else 0)

theorem defining_weight_sum {ι J : Type} [DecidableEq ι] [Fintype J]
    (p : J ↪ ι) (q : J → ι) (a : ι) :
    (∑ i, (definingWeight p q a i).toNat) ≤ 1 := by
  calc
    _ ≤ ∑ i, if p i = a then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      unfold definingWeight
      split_ifs <;> decide
    _ ≤ 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact p.injective ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

/-- A simultaneous system of rotation axes for the local circle
and the unaffected planes. An unused index may act trivially by
taking its two labels equal. -/
structure CircleFrame (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) where
  unit : ℂ
  nonzero : unit ≠ 0
  separates : Function.Injective fun m : ℤ ↦ unit ^ m
  circle : Option (Fin R.r) → K
  large : Basis R.LargeAxis ℂ R.LargeSpace
  small : Basis R.Axis ℂ R.SmallSpace
  up : Option (Fin R.r) ↪ R.LargeAxis
  down : Option (Fin R.r) → R.LargeAxis
  positive : Option (Fin R.r) ↪ R.Axis
  negative : Option (Fin R.r) → R.Axis
  vector : ∀ i a, α (circle i) (large a) = unit ^ definingWeight up down a i • large a
  rotation : ∀ i a, ρ (circle i) (small a) =
    rotationEntry unit (positive i) (negative i) a • small a

namespace CircleFrame
variable (F : CircleFrame α ρ) {n : ℕ}

def tensorBasis (n : ℕ) : Basis (R.LargeAxis × R.ColumnIndex n) ℂ
    (R.LargeSpace ⊗[ℂ] R.ColumnSpace n) :=
  F.large.tensorProduct (R.columnBasisOf F.small n)

def weight (i : Option (Fin R.r)) (p : R.LargeAxis × R.ColumnIndex n) : ℤ :=
  definingWeight F.up F.down p.1 i + columnWeight p.2 (F.positive i) (F.negative i)

theorem diagonal (i : Option (Fin R.r)) (p : R.LargeAxis × R.ColumnIndex n) :
    α.tprod (R.columnRepresentation ρ n) (F.circle i) (F.tensorBasis n p) =
      F.unit ^ F.weight i p • F.tensorBasis n p := by
  obtain ⟨a, T⟩ := p
  rw [tensorBasis, Basis.tensorProduct_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    F.vector, column_eigenvalue ρ _ _ _ _ F.nonzero (F.rotation i),
    TensorProduct.smul_tmul_smul, ← zpow_add₀ F.nonzero]
  rfl

/-- A local eigenvector with the required discrete-series weights on
the other planes. The eigenvalues are taken in the compact type itself. -/
def OccursWith (τ : Representation ℂ K U) (A : Finset (Fin R.r)) (t : ℕ) : Prop :=
  ∃ u : U, u ≠ 0 ∧ τ (F.circle none) u = F.unit ^ (t : ℤ) • u ∧
    ∀ i ∈ A, ∃ m : ℤ, (R.l i : ℤ) ≤ m ∧ τ (F.circle (some i)) u = F.unit ^ m • u

private theorem as_hits (T : R.ColumnIndex n) (a : R.Axis) :
    hits (R := R) (cells T) a = countAxis T a := by
  simp [hits, countAxis, Finset.sum_boole]

/-- One nonzero coordinate suffices for all rotations at once, so that
the total contribution of the large-row vector is counted exactly once. -/
theorem monomial {A : Finset (Fin R.r)} {t : ℕ}
    (j : τ.IntertwiningMap (α.tprod (R.columnRepresentation ρ n)))
    (hj : Function.Injective j) (ht : F.OccursWith τ A t) :
    Nonempty (R.CircleMonomial A t) := by
  obtain ⟨u, hu, he, hp⟩ := ht
  have hn : j u ≠ 0 := fun h ↦ hu (hj (h.trans (map_zero _).symm))
  obtain ⟨⟨a, T⟩, ha⟩ := exists_nonzero_coordinate (F.tensorBasis n) hn
  have hw (i) (m : ℤ) (h : τ (F.circle i) u = F.unit ^ m • u) :
      m = definingWeight F.up F.down a i + hits (R := R) (cells T) (F.positive i) -
        hits (R := R) (cells T) (F.negative i) := by
    have h₀ := congrArg j h
    rw [j.isIntertwining, map_smul] at h₀
    have h₁ := F.separates (diagonal_eigenvalue (F.tensorBasis n) _
      (fun p ↦ F.unit ^ F.weight i p) (F.diagonal i) ha h₀)
    simpa only [weight, columnWeight, as_hits, ← add_sub_assoc] using h₁
  refine ⟨cells T, cells_size T, F.positive, F.negative, definingWeight F.up F.down a,
    defining_weight_sum _ _ _, hw none _ he, ?_⟩
  intro i hi
  obtain ⟨m, hm, hv⟩ := hp i hi
  exact hm.trans (hw (some i) m hv).le

end CircleFrame
end IntegralDatum
end ClassicalFPP.SectionSix
