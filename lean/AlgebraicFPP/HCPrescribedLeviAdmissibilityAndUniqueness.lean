import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

local instance {U V : Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V] [TauCeti.Comodule ℂ A U] [TauCeti.Comodule ℂ A V] :
    AddCommGroup (TauCeti.Comodule.Hom ℂ A U V) := Module.addCommMonoidToAddCommGroup ℂ

end ClassicalFPP.Representations

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

variable {X : Langlands.HarishChandra.HC.{u} ρX.pair} {μ lambdaA : C.Weight}

/-- Once the inverse comparison places each inducing module in the same
nilradical cohomology, multiplicity one there proves inducing-datum
uniqueness. The prescribed highest weight identifies the compact types. -/
theorem inducing_unique_of_nilradical_subquotients_hc
    (hred : IsLinearlyReductive.{u} B) (Z : ABPTV.CorrespondingLeviDatum C X μ lambdaA)
    (M : Representations.{u} Q.leviPair)
    (hm : letI := Z.lowestType.action; letI := M.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin Z.lowestType.dim → ℂ) M.V) = 1)
    (hsub : ∀ W : ABPTV.CorrespondingLeviDatum C X μ lambdaA,
      Representations.IsSubquotient W.inducing M) :
    ∀ W : ABPTV.CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ W.inducing) := by
  intro W
  have hweight : Z.lowestWeight = W.lowestWeight :=
    add_right_cancel (Z.weight_shift.symm.trans W.weight_shift)
  have hocc : Z.lowestType.Occurs W.inducing.coaction :=
    C.leviType_occurs_of_same_highestWeight W.inducing Z.lowestType W.lowestType
      W.lowestWeight (hweight ▸ Z.lowest.2.1) W.lowest.2.1 W.lowest.1
  exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    C.leviPoints hred Z.irreducible W.irreducible (hsub Z) (hsub W) Z.lowestType.action
    Z.lowestType.simple.2 Z.lowest.1 hocc hm

end ClassicalFPP.BottomLayerCartan
