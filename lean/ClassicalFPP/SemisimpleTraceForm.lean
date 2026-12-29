import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

noncomputable section

open LieAlgebra LieModule Module

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {L : Type u} {V : Type v} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [AddCommGroup V] [Module ℂ V]
  [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V]

/-- For a faithful representation with zero trace form, Cartan's
criterion implies solvability of the represented Lie algebra. -/
theorem solvable_of_faithful_traceForm_eq_zero
    (hfaithful : Function.Injective (toEnd ℂ L V))
    (htrace : traceForm ℂ L V = 0) : IsSolvable L := by
  let D := derivedSeries ℂ L 1
  let ρ : D →ₗ⁅ℂ⁆ End ℂ V := (toEnd ℂ L V).comp D.incl
  let e : D ≃ₗ⁅ℂ⁆ ρ.range := LieEquiv.ofInjective ρ
    (hfaithful.comp Subtype.val_injective)
  have hnilV : LieModule.IsNilpotent D V :=
    isNilpotent_derivedSeries_of_traceForm_eq_zero htrace
  have hnilρ : LieRing.IsNilpotent ρ.range := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
    intro x
    apply LieAlgebra.isNilpotent_ad_of_isNilpotent
    obtain ⟨d, hd⟩ := x.property
    have hx : (⟨ρ d, ⟨d, rfl⟩⟩ : ρ.range) = x := Subtype.ext hd
    rw [← hx]
    exact (LieModule.isNilpotent_iff_forall' (R := ℂ)).mp hnilV d
  letI : LieRing.IsNilpotent D := e.nilpotent_iff_equiv_nilpotent.mpr hnilρ
  obtain ⟨n, hn⟩ := IsSolvable.solvable ℂ D
  rw [D.derivedSeries_eq_bot_iff] at hn
  refine IsSolvable.mk (R := ℂ) (k := n + 1) ?_
  change derivedSeriesOfIdeal ℂ L (n + 1) ⊤ = ⊥
  rw [derivedSeriesOfIdeal_add]
  exact hn

/-- The kernel of the trace form is an ideal, by invariance of the trace. -/
def traceFormRadical : LieIdeal ℂ L where
  __ := (traceForm ℂ L V).ker
  lie_mem := by
    intro x y hy
    have h : ∀ z, traceForm ℂ L V y z = 0 := fun z ↦
      LinearMap.congr_fun (LinearMap.mem_ker.mp hy) z
    apply LinearMap.mem_ker.mpr
    ext z
    simp only [traceForm_apply_lie_apply', h, neg_zero, LinearMap.zero_apply]

/-- The trace form of a faithful finite-dimensional representation of a
semisimple Lie algebra is nondegenerate. -/
theorem traceForm_nondegenerate_of_faithful [HasTrivialRadical ℂ L]
    (hfaithful : Function.Injective (toEnd ℂ L V)) :
    (traceForm ℂ L V).Nondegenerate := by
  let I := traceFormRadical (L := L) (V := V)
  have hf : Function.Injective (toEnd ℂ I V) := hfaithful.comp Subtype.val_injective
  have htrace : traceForm ℂ I V = 0 := by
    ext x y
    have hx : traceForm ℂ L V (x : L) = 0 := LinearMap.mem_ker.mp x.property
    exact LinearMap.congr_fun hx (y : L)
  letI : IsSolvable I := solvable_of_faithful_traceForm_eq_zero hf htrace
  have hI : I ≤ radical ℂ L := (LieIdeal.solvable_iff_le_radical ℂ L I).mp inferInstance
  rw [radical_eq_bot] at hI
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  exact le_antisymm hI bot_le

end ClassicalFPP

