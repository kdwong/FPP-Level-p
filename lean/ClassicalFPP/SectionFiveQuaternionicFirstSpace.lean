import ClassicalFPP.SectionFiveQuaternionicBoostDerivative
import ClassicalFPP.SectionFiveQuaternionicContinuousType

/-! The detecting coefficients occur among actual compact translates of first variations. -/

noncomputable section
open Metric
open scoped Quaternion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFive

theorem restricted_span_mem {K G V W : Type} [Monoid K] [Monoid G]
    [AddCommGroup V] [Module ℂ V] (π : G →* Module.End ℂ V) (ι : K →* G) (b : W → V)
    (R : Submodule ℂ V)
    (hR : R = Submodule.span ℂ (Set.range (fun p : K × W ↦ π (ι p.1) (b p.2))))
    (k : K) {v : V} (hv : v ∈ R) : π (ι k) v ∈ R := by
  subst R
  let M := Submodule.span ℂ (Set.range (fun p : K × W ↦ π (ι p.1) (b p.2)))
  have he : M ≤ M.comap (π (ι k)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,w⟩,rfl⟩
    exact Submodule.subset_span ⟨(k*h,w),by simp only [map_mul,Module.End.mul_apply]⟩
  exact he hv

variable (m : ℕ) (x : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "K" => endQuaternionUnitaryGroup (m + 1) × unitary ℍ

def endQuaternionEndFirstSpace : Submodule ℂ C(S, ℍ) :=
  Submodule.span ℂ (Set.range (fun p : K × ℍ ↦ endQuaternionInducedRepresentation x
    (endQuaternionCompactEmbedding p.1)
      (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) p.2)))

theorem endQuaternionConjugateOrbit_hasDerivAt (g : endQuaternionRankOneGroup (m + 1)) (w : ℍ) :
    HasDerivAt (fun t ↦ endQuaternionInducedRepresentation x (g * endQuaternionBoost m t * g⁻¹)
      (endQuaternionInducedRepresentation x g (ContinuousMap.const S w)))
      (endQuaternionInducedRepresentation x g
        (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w)) 0 := by
  let L := (endQuaternionInducedContinuous x g).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (endQuaternionBoost_constant_hasDerivAt m x w)
  change HasDerivAt (fun t ↦ endQuaternionInducedRepresentation x g
    (endQuaternionInducedRepresentation x (endQuaternionBoost m t) (ContinuousMap.const S w)))
    (endQuaternionInducedRepresentation x g
      (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w)) 0 at h
  have he (t : ℝ) : endQuaternionInducedRepresentation x (g * endQuaternionBoost m t * g⁻¹)
      (endQuaternionInducedRepresentation x g (ContinuousMap.const S w)) =
        endQuaternionInducedRepresentation x g
          (endQuaternionInducedRepresentation x (endQuaternionBoost m t) (ContinuousMap.const S w)) := by
    simp only [map_mul, Module.End.mul_apply]
    rw [(endQuaternionInducedRepresentation x).inv_self_apply]
  simpa only [he] using! h

theorem endQuaternionEndFirstSpace_generator (k : K) (w : ℍ) :
    endQuaternionInducedRepresentation x (endQuaternionCompactEmbedding k)
      (endQuaternionEndVariation x (EuclideanSpace.single (0, 0) 1 : E) w) ∈
        endQuaternionEndFirstSpace m x := Submodule.subset_span ⟨(k, w), rfl⟩

abbrev endQuaternionEndFirstSpace_stable :=
  restricted_span_mem («K» := K) (G := endQuaternionRankOneGroup (m + 1))
    (V := C(S, ℍ)) (W := ℍ)
    (endQuaternionInducedRepresentation (d := m + 1) x)
    (endQuaternionCompactEmbedding (d := m + 1))
    (endQuaternionEndVariation (d := m + 1) x (EuclideanSpace.single (0, 0) 1 : E))
    (endQuaternionEndFirstSpace m x) rfl


theorem endQuaternionEndFirstSpace_axis (hx : x + m ≠ 0) (w : ℍ) :
    star (endQuaternionContinuous (d := m + 1) 0) * ContinuousMap.const S w ∈
      endQuaternionEndFirstSpace m x := by
  have hc : 2 * (x + (m + 1 : ℕ) - 1) ≠ 0 := by
    have he : x + (m + 1 : ℕ) - 1 = x + m := by push_cast; ring
    rw [he]
    exact mul_ne_zero two_ne_zero hx
  apply ((endQuaternionEndFirstSpace m x).smul_mem_iff hc).mp
  rw [← endQuaternionEndVariation_average]
  apply (endQuaternionEndFirstSpace m x).sum_mem
  intro r _
  simpa only [endQuaternionInducedRepresentation_compact, endQuaternionCompactAction_one,
    LinearMap.id_apply] using endQuaternionEndFirstSpace_generator m x
      (endQuaternionDiagonal (fun _ ↦ endQuaternionBasisUnit r), 1) (star (endQuaternionBasis r) * w)

theorem endQuaternionEndFirstSpace_column (hx : x + m ≠ 0) (i : Fin (m + 1)) (w : ℍ) :
    star (endQuaternionContinuous i) * ContinuousMap.const S w ∈ endQuaternionEndFirstSpace m x := by
  have h := endQuaternionEndFirstSpace_stable m x
    (endQuaternionPermutation (Equiv.swap (0 : Fin (m + 1)) i), 1)
      (endQuaternionEndFirstSpace_axis m x hx w)
  simpa only [endQuaternionInducedRepresentation_compact, endQuaternionCompactAction_one,
    LinearMap.id_apply, endQuaternionLargeAction_permutation_column, Equiv.swap_apply_left] using! h

theorem endQuaternionEndFirstSpace_coefficient (hx : x + m ≠ 0)
    (v : PiLp 2 (fun _ : Fin (m + 1) ↦ ℍ)) :
    endQuaternionComplexCoefficient v ∈ endQuaternionEndFirstSpace m x := by
  change (∑ i, star (endQuaternionContinuous i) * ContinuousMap.const S (v i)) ∈ _
  exact (endQuaternionEndFirstSpace m x).sum_mem (fun i _ ↦ endQuaternionEndFirstSpace_column m x hx i (v i))

end ClassicalFPP.SectionFive
