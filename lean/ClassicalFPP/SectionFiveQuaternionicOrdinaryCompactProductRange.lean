import ClassicalFPP.SymplecticPairedCompactCentralizerRange
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProduct

/-! Exhaustion of the full original compact matrix centralizer by its prescribed factors. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ) (R : Type*) [CommRing R] [Algebra ℝ R]

/-- In the prescribed original line-residual coordinates, every compact
matrix centralizing the regular split element belongs to the prescribed
Sp(1)^s times Sp(m) product. This holds over EVERY real coefficient algebra. -/
theorem quaternionicOrdinaryCompactProductHom_range
    (d : Fin s → ℝ) (hd : ∀ i, d i ≠ 0) (hreg : Function.Injective (fun i ↦ d i ^ 2))
    (A : Matrix.symplecticGroup (Fin (s + m)) R) (N : Matrix.symplecticGroup (Fin s) R)
    (hX : Commute
      (Matrix.fromBlocks
        (quaternionicCompactBlockCoordinatesRing (Fin s) (Fin m) R
          ((symplecticReindex (S := R) finSumFinEquiv).symm A).val) 0 0 N.val)
      (pairedWeightedSplitBlock (Z := Fin m ⊕ Fin m)
        (symplecticLineWeightMatrix (fun i ↦ algebraMap ℝ R (d i)))
        (symplecticSignMatrix (Fin s) R))) :
    ∃ g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R,
      quaternionicOrdinaryCompactProductHom s m R g = (A, N) := by
  obtain ⟨g, T, hA, hN⟩ := symplecticPairedCompactCentralizer_range d hd hreg
    ((symplecticReindex (S := R) finSumFinEquiv).symm A) N hX
  refine ⟨(g, T), Prod.ext ?_ hN.symm⟩
  change symplecticReindex finSumFinEquiv (symplecticDirectSum (symplecticLineProduct (Fin s) R g, T)) = A
  rw [← hA]
  exact (symplecticReindex (S := R) finSumFinEquiv).apply_symm_apply A

end ClassicalFPP.SectionFive
