import ClassicalFPP.SectionSixColumnReduction
import ClassicalFPP.SectionSixHodgeSign

/-! Compact reciprocity and the multiplicity-one argument of Lemma 6.3. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.IntegralDatum

variable {M D : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup D] [Module ℂ D]

/-- Restriction of a compact intertwining space M to the positive
orientations of the plane factors. D is the tensor product of the
oriented discrete-series fibres. The coefficient of a tableau means
its exterior-column coordinate after compact Frobenius reciprocity.
The last two equations are the determinant-one and signed Hodge conditions.
No dimension or generation condition on M is assumed. -/
structure HarmonicRestriction (R : IntegralDatum) (z : ℂ)
    (M D : Type) [AddCommGroup M] [Module ℂ M] [AddCommGroup D] [Module ℂ D] where
  coefficient : M →ₗ[ℂ] R.Tableau → D
  faithful : Function.Injective coefficient
  rotations : Fin R.r → End ℂ D
  bounds : ∀ (i : Fin R.r) (k : ℤ) (v : D), v ≠ 0 → rotations i v = (k : ℂ) • v → R.l i ≤ k
  equivariant : ∀ m T i, rotations i (coefficient m T) =
    ((T.planeWeight i : ℤ) : ℂ) • coefficient m T
  extract : Dual ℂ D
  lowest : ∀ v, (∀ i, rotations i v = (R.l i : ℂ) • v) → extract v = 0 → v = 0
  signs : ∀ m (S : R.Subset) (s : evenAxisSigns (Fin R.f)),
    axisCharacterScalar S.val s * extract (coefficient m (R.addPlanes S)) =
      axisCharacterScalar R.odd s * extract (coefficient m (R.addPlanes S))
  hodge : ∀ m (hm : R.Mid) (S : R.Subset),
    middleHodgeCoefficient hm S * extract (coefficient m (R.addPlanes S)) =
      z * extract (coefficient m (R.addPlanes (complementaryColumn S hm)))

namespace HarmonicRestriction
variable {R : IntegralDatum} {z : ℂ} (F : R.HarmonicRestriction z M D)

theorem saturation {m : M} {T : R.Tableau} (h : F.coefficient m T ≠ 0) :
    T.Prescribed := fun i ↦ F.bounds i _ _ h (F.equivariant m T i)

/-- Restriction to the one remaining column. -/
def restriction : M →ₗ[ℂ] R.axisFibre z where
  toFun m := ⟨R.realColumn (fun T ↦ F.extract (F.coefficient m T)),
    R.realColumn_mem (F.signs m) (F.hodge m)⟩
  map_add' m n := by
    apply Subtype.ext
    change R.realColumn _ = R.realColumn _ + R.realColumn _
    rw [← map_add]
    congr 1
    ext T
    simp
  map_smul' c m := by
    apply Subtype.ext
    change R.realColumn _ = c • R.realColumn _
    rw [← map_smul]
    congr 1
    ext T
    simp

theorem restriction_injective : Function.Injective F.restriction := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  have hz : R.realColumn (fun T ↦ F.extract (F.coefficient m T)) = 0 :=
    congrArg Subtype.val hm
  apply F.faithful
  rw [map_zero]
  funext T
  change F.coefficient m T = 0
  by_contra h
  have ht := F.saturation h
  refine h (F.lowest _ (fun i ↦ ?_) ?_)
  · rw [F.equivariant, (T.plane_saturation ht i).2.2, Int.cast_natCast]
  have hcoord := R.realColumn_coord (fun U ↦ F.extract (F.coefficient m U))
    ⟨T.realSubset, T.realSubset_card ht⟩
  rw [hz, map_zero, R.addPlanes_recovers ht] at hcoord
  exact hcoord.symm

include F in
theorem hodge_sign [Nontrivial M] : R.HodgeSign z := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  apply hodge_sign_of_mem (F.restriction m).property
  exact fun h ↦ hm (F.restriction_injective ((Subtype.ext h).trans (map_zero _).symm))

private theorem dim_one {N : Type} [AddCommGroup N] [Module ℂ N] [Nontrivial M]
    (L : M →ₗ[ℂ] N) (hL : Function.Injective L) (hn : finrank ℂ N = 1) :
    finrank ℂ M = 1 := by
  let _ : FiniteDimensional ℂ N := FiniteDimensional.of_finrank_eq_succ hn
  let _ : FiniteDimensional ℂ M := FiniteDimensional.of_injective L hL
  have hle := L.finrank_le_finrank_of_injective hL
  rw [hn] at hle
  exact le_antisymm hle (Nat.succ_le_of_lt (finrank_pos (R := ℂ) (M := M)))

include F in
/-- If the lowest type occurs, the compact Frobenius space has dimension
one. This includes both signed middle constituents. -/
theorem multiplicity_one (hf : 0 < R.f) [Nontrivial M] :
    finrank ℂ M = 1 := by
  exact dim_one (N := ↥(R.axisFibre z)) F.restriction F.restriction_injective
    (axisFibre_dimension hf F.hodge_sign)

end HarmonicRestriction
end ClassicalFPP.SectionSix.IntegralDatum
