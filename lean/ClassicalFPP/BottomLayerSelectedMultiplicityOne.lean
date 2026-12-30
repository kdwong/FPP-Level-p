import SharedGK.Modules.Basic
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.CompactMultiplicityOneSubquotients

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV.CorrespondingLeviDatum

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {X : Langlands.HarishChandra.HC.{0} ρX.pair} {μ lambdaA : C.Weight}
  (Z : CorrespondingLeviDatum C X μ lambdaA)

local notation "I" => Q.rightCohomologicalInduction Q.degree Z.inducing

/-- A prescribed lowest compact type of multiplicity one in the
induced module determines the irreducible constituent containing it. -/
theorem selected_constituent_unique_of_compact_multiplicity_one
    (hred : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀) (hδ : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ)
    (hm : letI := δ.action; letI := (I).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) (I).V) = 1) :
    ∀ Y : Representations.{0} P.pairCoordinates, Y.IsIrreducible →
      Representations.IsSubquotient Y (I) → δ.Occurs Y.coaction →
      Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y) := by
  intro Y hY hsub hocc
  exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    C.ambientPoints hred hX hY Z.selected hsub δ.action δ.simple.2 hδ.1 hocc hm

end ClassicalFPP.ABPTV.CorrespondingLeviDatum
