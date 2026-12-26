import ClassicalFPP.SectionSixCircleFrame
import ClassicalFPP.SectionSixGenerated
import ClassicalFPP.SectionSixOccurrence

/-! The sphere end of the compact branching estimate. -/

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

/-- A constituent of the compact span is also a subrepresentation
of the full tensor of the defining and column representations. -/
theorem tensor_embedding {n : ℕ} [IsIrreducible τ]
    (S : Subrepresentation (α.tprod (R.columnRepresentation ρ n)))
    (ho : Occurs (V := ↥S.toSubmodule) τ S.toRepresentation) :
    ∃ j : τ.IntertwiningMap (α.tprod (R.columnRepresentation ρ n)), Function.Injective j := by
  obtain ⟨f, hf⟩ := ho
  have h := (IsIrreducible.injective_or_eq_zero (V := U) (W := ↥S.toSubmodule)
    (ρ := τ) (σ := S.toRepresentation) f).resolve_right hf
  exact ⟨(inclusion (V := R.LargeSpace ⊗[ℂ] R.ColumnSpace n) S).comp f, fun _ _ e ↦ h (Subtype.ext e)⟩

/-- At the sphere end the rotation acts only on the larger group. -/
structure EndCircle (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) where
  unit : ℂ
  separates : Function.Injective fun m : ℤ ↦ unit ^ m
  circle : K
  large : Basis R.LargeAxis ℂ R.LargeSpace
  up : R.LargeAxis
  down : R.LargeAxis
  vector : ∀ a, α circle (large a) =
    unit ^ ((if up = a then 1 else 0 : ℤ) - (if down = a then 1 else 0)) • large a
  fixed : ρ circle = 1

namespace EndCircle
variable (F : EndCircle α ρ) {n t : ℕ}

def weight (a : R.LargeAxis) : ℤ :=
  (if F.up = a then 1 else 0) - (if F.down = a then 1 else 0)

theorem columns_fixed (T : R.ColumnIndex n) :
    R.columnRepresentation ρ n F.circle (R.columnBasis n T) = R.columnBasis n T := by
  have h (a) : ρ F.circle (Pi.basisFun ℂ R.Axis a) =
      (1 : ℂ) • Pi.basisFun ℂ _ a := by rw [F.fixed, one_smul]; rfl
  rw [columnBasis, diagonal_columns ρ _ F.circle (fun _ ↦ 1) h]
  simp

theorem diagonal (n : ℕ) (p : R.LargeAxis × R.ColumnIndex n) :
    α.tprod (R.columnRepresentation ρ n) F.circle
      ((F.large.tensorProduct (R.columnBasis n)) p) =
      F.unit ^ F.weight p.1 • (F.large.tensorProduct (R.columnBasis n)) p := by
  obtain ⟨a, T⟩ := p
  rw [Basis.tensorProduct_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    F.vector, F.columns_fixed, TensorProduct.smul_tmul']
  rfl

theorem degree (j : τ.IntertwiningMap (α.tprod (R.columnRepresentation ρ n)))
    (hj : Function.Injective j)
    (ht : ∃ u, u ≠ 0 ∧ τ F.circle u = F.unit ^ (t : ℤ) • u) : t = 0 ∨ t = 1 := by
  obtain ⟨u, hu, he⟩ := ht
  have hn : j u ≠ 0 := fun h ↦ hu (hj (h.trans (map_zero _).symm))
  let b := F.large.tensorProduct (R.columnBasis n)
  obtain ⟨⟨a, T⟩, ha⟩ := exists_nonzero_coordinate b hn
  have h := congrArg j he
  rw [j.isIntertwining, map_smul] at h
  have e : (t : ℤ) = F.weight a := F.separates (diagonal_eigenvalue b _
    (fun p ↦ F.unit ^ F.weight p.1) (F.diagonal n) ha h)
  unfold weight at e
  split_ifs at e <;> omega

end EndCircle
end IntegralDatum
end ClassicalFPP.SectionSix
