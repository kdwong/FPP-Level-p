import ClassicalFPP.CompactSemisimple

/-! Finite-dimensional compact representations with continuous matrix coefficients. -/

noncomputable section

namespace ClassicalFPP

/-- Haar averaging and the orthogonal-complement argument apply whenever
all matrix coefficients of a finite-dimensional compact representation
are continuous. No choice of differentiable structure is required. -/
theorem representation_semisimple_of_continuous_coefficients
    {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ K V)
    (hρ : ∀ (v : V) (φ : Module.Dual ℂ V), Continuous (fun k ↦ φ (ρ k v))) :
    Representation.IsSemisimpleRepresentation ρ := by
  let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    (Module.finBasis ℂ V).equivFun.trans
      (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ V) → ℂ)).symm
  let : NormedAddCommGroup V := NormedAddCommGroup.induced V _ e e.injective
  let : InnerProductSpace ℂ V := InnerProductSpace.induced e
  have hc (v : V) : Continuous (fun k ↦ ρ k v) := by
    have hec : Continuous (fun k ↦ e (ρ k v)) := by
      change Continuous (fun k ↦ WithLp.toLp 2 (fun i ↦ e (ρ k v) i))
      apply (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℂ V) ↦ ℂ)).comp
      apply continuous_pi
      intro i
      exact hρ v ((LinearMap.proj i).comp
        ((WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ V) → ℂ)).toLinearMap.comp e.toLinearMap))
    exact (e.toContinuousLinearEquiv.symm.continuous.comp hec).congr
      (fun k ↦ e.symm_apply_apply (ρ k v))
  exact representation_semisimple_of_positive_invariant ρ (averagedHermitianForm ρ hc)
    (averagedHermitianForm_symm ρ hc) (averagedHermitianForm_positive ρ hc)
    (averagedHermitianForm_invariant ρ hc)

end ClassicalFPP
