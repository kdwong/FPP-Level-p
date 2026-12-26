import ClassicalFPP.SectionFourCentralOrdinaryRelativeData
import ClassicalFPP.SectionFourCentralOrdinaryCompactKernel

/-! The original parabolic and compact stabilizer in the central relative datum. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private abbrev N := centralOriginalOrdinaryRelativeData s hs hpos μ hμ hlen hform
private abbrev G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
private local instance : (G s hs hpos μ hμ hlen hform).cartan.IsCartanSubalgebra :=
  (G s hs hpos μ hμ hlen hform).isCartan

/-- The parabolic of the relative datum is the actual ordinary root parabolic. -/
theorem centralOriginalOrdinaryRelative_parabolic :
    (N s hs hpos μ hμ hlen hform).parabolic =
      nonnegativeRootSubalgebra (G s hs hpos μ hμ hlen hform).cartan
        (G s hs hpos μ hμ hlen hform).splitGrading := rfl

/-- The projection in the relative datum is the previously proved
Lie-algebra retraction onto the actual split centralizer. -/
theorem centralOriginalOrdinaryRelative_projection :
    (N s hs hpos μ hμ hlen hform).projection =
      centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform := rfl

/-- The compact restriction of the actual datum is surjective. -/
theorem centralOriginalOrdinaryRelative_compact_surjective :
    Function.Surjective
      (N s hs hpos μ hμ hlen hform).compact.coordinate :=
  centralOriginalOrdinaryComplexRestriction_surjective s hs

/-- The compact restriction has exactly the ideal fixing the original
real split element, including its disconnected components. -/
theorem centralOriginalOrdinaryRelative_compact_kernel :
    RingHom.ker
        (N s hs hpos μ hμ hlen hform).compact.coordinate.toAlgHom.toRingHom =
      OrdinaryInduction.SRV.vectorFixingIdeal
        ((originalSymplecticCartanPair n).pairCoordinates.adjoint)
        ((1 : ℂ) ⊗ₜ[ℝ] (G s hs hpos μ hμ hlen hform).realSplit) := by
  exact centralOriginalOrdinaryComplexRestriction_kernel s hs

end ClassicalFPP.SectionFour
