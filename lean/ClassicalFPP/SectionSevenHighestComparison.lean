import ClassicalFPP.CompactTypeHighestComparison

/-! Uniqueness of compact types in the presence of a compatible
Cartan subalgebra for cohomological induction. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {μ ν : CompactType A₀} {χ : Dual ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀

include C in
theorem same_highest_equiv (hμ : D.IsHighestWeight μ χ) (hν : D.IsHighestWeight ν χ) :
    letI := μ.action
    letI := ν.action
    ∃ f : TauCeti.Comodule.Hom ℂ (A) (Fin μ.dim → ℂ) (Fin ν.dim → ℂ), Function.Bijective f :=
  D.same_highest_equiv C.ambientPoints C.ambientConnected
    C.compactRootSpace_lie_eq_smul hμ hν

include C in
theorem same_highest_isotypic [AddCommGroup V] [Module ℂ V]
    (hμ : D.IsHighestWeight μ χ) (hν : D.IsHighestWeight ν χ) (c : RationalRepresentation A₀ V) :
    μ.isotypic c ≤ ν.isotypic c :=
  D.same_highest_isotypic C.ambientPoints C.ambientConnected
    C.compactRootSpace_lie_eq_smul hμ hν c

end ClassicalFPP.SectionSeven
