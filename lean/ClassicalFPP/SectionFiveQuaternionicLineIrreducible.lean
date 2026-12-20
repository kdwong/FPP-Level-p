import ClassicalFPP.SectionFiveQuaternionicLineEigenline
import ClassicalFPP.ContinuousSymmetricPower
import ClassicalFPP.FiniteContinuousSemisimple
import ClassicalFPP.CyclicEigenlineIrreducible
import Mathlib.Topology.Algebra.Star.Unitary

/-! Irreducibility of the actual quaternionic compact line coefficient. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion TensorProduct

namespace ClassicalFPP.SectionFive

instance quaternionicComplexSymmetricPower_finite (k : ℕ) :
    Module.Finite ℂ (Sym[ℂ]^k (ℂ × ℂ)) :=
  Module.Finite.of_surjective (SymmetricPower.mk ℂ (Fin k) (ℂ × ℂ))
    (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin k) (ℂ × ℂ)))

private instance quaternionicUnitary_compactSpace : CompactSpace (unitary ℍ) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : ℍ) 1).of_isClosed_subset isClosed_unitary
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_coe_unitary (⟨q, hq⟩ : unitary ℍ)]

private theorem quaternionicUnitDefining_continuous_coefficients
    (v : ℂ × ℂ) (φ : Module.Dual ℂ (ℂ × ℂ)) :
    Continuous (fun u : unitary ℍ ↦
      φ (quaternionicLineComplexNormalized (Unitary.toUnits u) v)) := by
  have hc : Continuous (fun u : unitary ℍ ↦ quaternionComplexCoordinates (u : ℍ)) :=
    quaternionComplexCoordinates.toContinuousLinearEquiv.continuous.comp continuous_subtype_val
  have ha : Continuous (fun u : unitary ℍ ↦
      ((quaternionComplexCoordinates (u : ℍ)).1 * v.1 -
        star (quaternionComplexCoordinates (u : ℍ)).2 * v.2,
       (quaternionComplexCoordinates (u : ℍ)).2 * v.1 +
        star (quaternionComplexCoordinates (u : ℍ)).1 * v.2)) :=
    ((hc.fst.mul continuous_const).sub (hc.snd.star.mul continuous_const)).prodMk
      ((hc.snd.mul continuous_const).add (hc.fst.star.mul continuous_const))
  have hA : Continuous (fun u : unitary ℍ ↦
      quaternionicLineComplexNormalized (Unitary.toUnits u) v) :=
    ha.congr (fun u ↦ (quaternionicLineComplexNormalized_apply_of_norm_one (Unitary.toUnits u)
      (CStarRing.norm_coe_unitary u) v).symm)
  exact φ.toContinuousLinearMap.continuous.comp hA

/-- Every matrix coefficient of the compact symmetric power is continuous. -/
theorem quaternionicUnitSymmetricPower_continuous_coefficients (k : ℕ)
    (v : Sym[ℂ]^k (ℂ × ℂ)) (φ : Module.Dual ℂ (Sym[ℂ]^k (ℂ × ℂ))) :
    Continuous (fun u : unitary ℍ ↦ φ (quaternionicUnitSymmetricPower k u v)) := by
  let A := quaternionicLineComplexNormalized.comp Unitary.toUnits
  apply symmetricPower_continuous_coefficients A
    quaternionicUnitDefining_continuous_coefficients k (quaternionicUnitSymmetricPower k) ?_ v φ
  intro u x
  exact (exists_symmetricPower_representation quaternionicLineComplexNormalized k).choose_spec
    (Unitary.toUnits u) x

/-- The compact symmetric power is semisimple by the existing Haar
averaging and invariant orthogonal-complement arguments. -/
theorem quaternionicUnitSymmetricPower_semisimple (k : ℕ) :
    Representation.IsSemisimpleRepresentation (quaternionicUnitSymmetricPower k) := by
  letI : MeasurableSpace (unitary ℍ) := borel _
  letI : BorelSpace (unitary ℍ) := ⟨rfl⟩
  exact representation_semisimple_of_continuous_coefficients (quaternionicUnitSymmetricPower k)
    (quaternionicUnitSymmetricPower_continuous_coefficients k)

/-- The actual compact quaternionic line coefficient `Sym^k ℂ²` is
irreducible, including degree zero. -/
theorem quaternionicUnitSymmetricPower_irreducible (k : ℕ) :
    Representation.IsIrreducible (quaternionicUnitSymmetricPower k) := by
  letI := quaternionicUnitSymmetricPower_semisimple k
  obtain ⟨u, z, hline⟩ := quaternionicUnitSymmetricPower_extremal_eigenline k
  have he : quaternionicUnitSymmetricPower k u (quaternionicLineComplexHighest k) =
      z ^ k • quaternionicLineComplexHighest k := by
    apply Module.End.mem_eigenspace_iff.mp
    rw [hline]
    exact Submodule.mem_span_singleton_self _
  apply irreducible_of_cyclic_eigenline (quaternionicUnitSymmetricPower k)
    (quaternionicLineComplexHighest k) (quaternionicLineComplexHighest_ne_zero k)
    (quaternionicUnitSymmetricPower_cyclic k) u (z ^ k) he
  intro w hw
  rw [← hline]
  exact Module.End.mem_eigenspace_iff.mpr hw

end ClassicalFPP.SectionFive
