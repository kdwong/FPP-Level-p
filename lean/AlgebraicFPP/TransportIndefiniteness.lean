import SharedGK.Modules.Basic
import AlgebraicFPP.TransportInvariantForm
import AlgebraicFPP.Main

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule RationalComodule SectionTen TauCeti.Comodule
open scoped Classical

namespace SectionTen.Identifies
open ABPTV Langlands.HarishChandra
variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] 
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair A h}
  [rP : P.pairCoordinates.Presentation] [rQ : Q.pairCoordinates.Presentation]
  {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (i : Identifies P.pairCoordinates Q.pairCoordinates (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) j)

variable (X : HC.{0} rP.pair)

variable (hr : ∀ y : h, ∃ x : g, j (1 ⊗ₜ[ℝ] y) = 1 ⊗ₜ[ℝ] x)
  (b : InvariantHermitianForm rP X)

theorem pullHC_nondegenerate (hb : b.Nondegenerate) : (i.pullHC_form X hr b).Nondegenerate := hb

theorem indefinite_of_pullHC {D : CompactWeightData Q} {W : CompactWeightData P}
    (hle : ABPTV.firstLevel rQ D (i.pullHC rQ.separates X) ≤ ABPTV.firstLevel rP W X)
    (hf : IndefiniteOn (i.pullHC_form X hr b).toForm
      (ABPTV.firstLevel rQ D (i.pullHC rQ.separates X))) :
    IndefiniteOn b.toForm (ABPTV.firstLevel rP W X) := by
  obtain ⟨v,hv,w,hw,hpos,hneg⟩ := hf
  exact ⟨v,hle hv,w,hle hw,hpos,hneg⟩

end SectionTen.Identifies
end ClassicalFPP
