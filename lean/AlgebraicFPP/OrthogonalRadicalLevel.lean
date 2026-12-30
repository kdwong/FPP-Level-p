import ClassicalFPP.PairedGradeCount
import ClassicalFPP.PairedIncidentCount
import ClassicalFPP.WeaklyGoodRealization

/-! The radical half-sum in the full Cartan, with the short-root
contribution retained. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix

variable {A g B I : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  [Fintype I] [DecidableEq I]

/-- At a positive level, the coefficient of twice the half-sum
depends only on the smaller absolute levels, the multiplicity of
the chosen level, and the presence of short roots. -/
theorem positive_radical_level (E : Type)
    (e : Basis I ℂ (Dual ℂ Q.C.h))
    (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots E e)
    (y : I → ℝ) (hg : ∀ i, (e i Q.grading).re = y i)
    (i : I) {a : ℝ} (ha : 0 < a) (hi : y i = a) :
    e.repr (2 • Q.rhoU) i = levelTrace y a + if Nonempty E then 1 else 0 := by
  let G : Dual ℂ Q.C.h →ₗ[ℂ] ℂ := LinearMap.applyₗ Q.grading
  have hα (u : Q.C.h.root) : G (Q.C.rootSystem.root u) = u.1 Q.grading := rfl
  have hr : Q.rhoU = (1 / 2 : ℂ) •
      ∑ u ∈ Finset.univ.filter (fun u ↦ 0 < (G (Q.C.rootSystem.root u)).re),
        Q.C.rootSystem.root u := by
    simp_rw [hα]; rfl
  rw [hr,two_smul,← add_smul,show (1/2 : ℂ) + 1/2 = 1 by norm_num,one_smul,
    orthogonal_radical_coefficient E e i Q.C.rootSystem.root Q.C.rootSystem.root.injective he G]
  have h (j : I) : (G (e j)).re = y j := hg j
  simp only [h]
  change doubleRadical y i + (if Nonempty E then gradeSign (y i) else 0) = _
  rw [doubleRadical_positive y i ha hi,hi,gradeSign_positive ha]

/-- Contribution from the two possible unpaired real axes. -/
theorem axes_parity (ε δ : ℕ) (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    (2 : ℂ) * (ε * δ : ℕ) + (if Nonempty (Fin ((ε + δ) % 2)) then 1 else 0) =
      (ε : ℂ) + δ := by
  interval_cases ε <;> interval_cases δ <;> norm_num [Fin.pos_iff_nonempty.symm]

end ClassicalFPP.SectionSix
