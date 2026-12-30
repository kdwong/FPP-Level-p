import SharedGK.Modules.Basic
import AlgebraicFPP.TransportCompactHighest
import AlgebraicFPP.TransportCompactNeighbor
import AlgebraicFPP.TransportCoactionIdentity
import AlgebraicFPP.HCLevelCoaction

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open ABPTV Langlands.HarishChandra LieModule RationalComodule SectionTen TauCeti.Comodule
open scoped Classical

namespace CompactWeightData
variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] 
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair A h} (D : CompactWeightData Q)
  {H : LieSubalgebra ℂ P.k} [H.IsCartanSubalgebra] (t : CartanTransport D.h H)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "W" => D.transported t hs

variable [rP : P.pairCoordinates.Presentation] [rQ : Q.pairCoordinates.Presentation]
  {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (i : Identifies P.pairCoordinates Q.pairCoordinates (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) j)
  (hi : t.F = i.compactLie)

include hi in
/-- Every isotypic summand of the first noncompact level remains in
the first noncompact level after the change of Lie coordinates. -/
theorem firstLevel_transported (X : HC.{0} rP.pair) :
    ABPTV.firstLevel rQ D (i.pullHC rQ.separates X) ≤ ABPTV.firstLevel rP (W) X := by
  rw [firstLevel_coaction, firstLevel_coaction, i.pullHC_same]
  unfold rationalFirstNoncompactLevel
  refine iSup_le fun σ ↦ iSup_le ?_
  rintro ⟨τ,hτ,hσ⟩
  exact le_iSup_of_le σ (le_iSup_of_le
    ⟨τ,D.lowest_transported t hs i hi _ τ hτ,
      hσ.imp_right (neighbor_coordinates i D (W) τ σ).mp⟩ le_rfl)

end CompactWeightData
end ClassicalFPP
