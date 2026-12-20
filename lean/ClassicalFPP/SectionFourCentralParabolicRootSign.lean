import ClassicalFPP.SectionFourCentralOrdinaryRootReality
import ClassicalFPP.SectionFourOriginalBottomInput

/-! The signed-content compact weight defines precisely the original
theta-stable parabolic, root by root. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private theorem originalContent_rootSpace_le_iff
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hc : signedContent mu ≠ 0)
    (beta : (originalContentParabolic n mu hmu hc).C.h.root) :
    (rootSpace (originalContentParabolic n mu hmu hc).C.h
      (beta.1 : (originalContentParabolic n mu hmu hc).C.h → ℂ)).toSubmodule ≤
        (originalContentParabolic n mu hmu hc).q.toSubmodule ↔
      0 ≤ (beta.1 (originalContentParabolic n mu hmu hc).grading).re := by
  let Q := originalContentParabolic n mu hmu hc
  change (rootSpace Q.C.h (beta.1 : Q.C.h → ℂ)).toSubmodule ≤
      (nonnegativeRootSubalgebra Q.C.h Q.grading).toSubmodule ↔
        0 ≤ (beta.1 Q.grading).re
  constructor
  · intro hle
    by_contra hn
    have hneg : 0 < (beta.1 (-Q.grading)).re := by
      simpa only [map_neg, Complex.neg_re] using neg_pos.mpr (lt_of_not_ge hn)
    have hp : (rootSpace Q.C.h (beta.1 : Q.C.h → ℂ)).toSubmodule ≤
        (positiveRootSubalgebra Q.C.h (-Q.grading)).toSubmodule := by
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      exact le_iSup_of_le beta.1.toLinear (le_iSup_of_le hneg le_rfl)
    have hd : Disjoint (nonnegativeRootSubalgebra Q.C.h Q.grading).toSubmodule
        (positiveRootSubalgebra Q.C.h (-Q.grading)).toSubmodule := by
      simpa only [neg_neg] using
        (isCompl_positive_nonpositive_rootSubalgebra Q.C.h (-Q.grading)).symm.disjoint
    have hz : (rootSpace Q.C.h (beta.1 : Q.C.h → ℂ)).toSubmodule = ⊥ :=
      disjoint_self.mp (hd.mono hle hp)
    obtain ⟨x, hx, hxne⟩ := beta.1.exists_ne_zero
    have hx' : x ∈ (rootSpace Q.C.h (beta.1 : Q.C.h → ℂ)).toSubmodule := hx
    rw [hz, Submodule.mem_bot] at hx'
    exact hxne hx'
  · intro hbeta
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    exact le_iSup_of_le beta.1.toLinear (le_iSup_of_le hbeta le_rfl)

/-- The compact pairing with the prescribed signed-content weight is
nonnegative exactly on the roots of the actual original parabolic. -/
theorem originalContent_exact_parameter_parabolic
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hc : signedContent mu ≠ 0)
    (beta : (originalContentParabolic n mu hmu hc).C.h.root) :
    0 ≤ (originalNativeCompactWeightData n).weightForm
      (originalNativeCompactWeight n (fun i ↦ (signedContent mu i : ℂ)))
      ((originalContentBottomLayerCartan n mu hmu hc).root beta) ↔
    (rootSpace (originalContentParabolic n mu hmu hc).C.h
      (beta.1 : (originalContentParabolic n mu hmu hc).C.h → ℂ)).toSubmodule ≤
        (originalContentParabolic n mu hmu hc).q.toSubmodule := by
  have hpair : (originalNativeCompactWeightData n).weightForm
      (originalNativeCompactWeight n (fun i ↦ (signedContent mu i : ℂ)))
      ((originalContentBottomLayerCartan n mu hmu hc).root beta) =
        (beta.1 (originalContentParabolic n mu hmu hc).grading).re := by
    exact originalNativeCompactWeightForm_full_root n (signedContent mu) beta
  rw [hpair]
  exact (originalContent_rootSpace_le_iff n mu hmu hc beta).symm

end ClassicalFPP.SectionFour
