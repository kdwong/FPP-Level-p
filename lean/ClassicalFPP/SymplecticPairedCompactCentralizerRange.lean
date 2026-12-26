import ClassicalFPP.PairedSymplecticCompactCentralizer
import ClassicalFPP.SymplecticLineProductRange
import ClassicalFPP.SymplecticProductEmbedding

/-! The full paired symplectic compact matrix centralizer is the prescribed line and residual product. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP

variable {I J R : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R] [Algebra ℝ R]

/-- Over every real algebra the full symplectic compact centralizer is
the independent rank-one line product and the residual symplectic factor,
with exactly the prescribed sign conjugation in the negative factor. -/
theorem symplecticPairedCompactCentralizer_range
    (d : I → ℝ) (hd : ∀ i, d i ≠ 0) (hreg : Function.Injective (fun i ↦ d i ^ 2))
    (A : Matrix.symplecticGroup (I ⊕ J) R) (N : Matrix.symplecticGroup I R)
    (hX : Commute
      (Matrix.fromBlocks (SectionFive.quaternionicCompactBlockCoordinatesRing I J R A.val) 0 0 N.val)
      (pairedWeightedSplitBlock (Z := J ⊕ J)
        (symplecticLineWeightMatrix (fun i ↦ algebraMap ℝ R (d i))) (symplecticSignMatrix I R))) :
    ∃ (g : I → Matrix.symplecticGroup (Fin 1) R) (T : Matrix.symplecticGroup J R),
      A = symplecticDirectSum (symplecticLineProduct I R g, T) ∧
        N = symplecticSignConjugation I R (symplecticLineProduct I R g) := by
  let E := SectionFive.quaternionicCompactBlockCoordinatesRing I J R
  obtain ⟨L, T, hblock, hL⟩ := pairedSymplecticCompactCentralizer_decomposition d hd hreg (E A.val) N.val hX
  have hA : E A.val = Matrix.fromBlocks L 0 0 T := congrArg Matrix.toBlocks₁₁ hblock
  have hN : N.val = symplecticSignMatrix I R * L * symplecticSignMatrix I R :=
    congrArg Matrix.toBlocks₂₂ hblock
  have hm : E.symm (Matrix.fromBlocks L 0 0 T) ∈ Matrix.symplecticGroup (I ⊕ J) R := by
    rw [← hA, E.symm_apply_apply]
    exact A.property
  obtain ⟨hLS, hTS⟩ := (symplectic_directSum_mem_iff L T).mp hm
  obtain ⟨g, hg⟩ := symplecticLineProduct_surjective_of_support (⟨L, hLS⟩ : Matrix.symplecticGroup I R) hL
  refine ⟨g, ⟨T, hTS⟩, ?_, ?_⟩
  · apply Subtype.ext
    apply E.injective
    change E A.val = E (E.symm (Matrix.fromBlocks (symplecticLineProduct I R g).val 0 0 T))
    rw [E.apply_symm_apply, hg]
    exact hA
  · apply Subtype.ext
    change N.val = symplecticSignMatrix I R * (symplecticLineProduct I R g).val * symplecticSignMatrix I R
    rw [hg]
    exact hN

end ClassicalFPP
