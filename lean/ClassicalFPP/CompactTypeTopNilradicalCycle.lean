import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCPrescribedLeviTopNilradicalType
import ClassicalFPP.PrescribedLeviTopNilradicalType

noncomputable section

open TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "R" => Q.noncompactRadicalDegree
local notation "hB" => C.leviPoints

variable (X : Langlands.HarishChandra.HC.{0} ρX.pair)

private abbrev ambientAtLevi : Representations Q.ambientPair :=
  Representations.restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)

local notation "Y" => ambientAtLevi (Q := Q) X
local notation "J" => Q.nilradicalComplexAtLevi hB Y

/-- An occurring compact type of the prescribed highest weight gives a
nonzero closed cochain in the top noncompact filtration term. -/
theorem exists_topNilradicalCycle_of_compactType
    (δ : CompactType A₀) (μ : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) :
    ∃ z : ((J).term (0 + R)).V, z ∈ Q.nilradicalCochainFiltration hB Y (0 + R) R ∧
      (J).d (0 + R) z = 0 ∧ z ≠ 0 := by
  obtain ⟨τ, _, _, _, f, hf, hF⟩ := C.exists_compactLeviType_in_topNilradicalCocycles_hc X δ μ hδ hocc
  let _ := τ.action
  let _ := ((J).term (0 + R)).coaction
  let _ : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  obtain ⟨v, hv⟩ := exists_ne (0 : Fin τ.dim → ℂ)
  refine ⟨f v, (hF v).1, (hF v).2, ?_⟩
  intro he
  exact hv (hf (he.trans f.toLinearMap.map_zero.symm))

end ClassicalFPP.BottomLayerCartan
