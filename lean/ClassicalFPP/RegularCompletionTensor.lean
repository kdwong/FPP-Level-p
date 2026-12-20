import ClassicalFPP.CompactRegularHom
import ClassicalFPP.CompactRegularDensity
import ClassicalFPP.RegularHomTensor
import ClassicalFPP.PairTensorAdjunction

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  {P : AlgebraicPair C g} (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hC : AlgebraicPointsSeparate C)

local notation "ℋ" => algebra D hD hfin P hP
local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
local notation "hr" => CompactHecke.compactRegularCoaction D hD hfin
local notation "E" => CompactHecke.regularDensityEquiv D hD hfin i₀ h₀

/-- The full regular-module completion before taking the locally unital part. -/
abbrev RegularCompletion (X : PairModule.{u} P) :=
  BalancedTensor.intertwiners (X := ℋ) (Y := X.V)
    (NonUnitalAlgHom.lmul ℂ ℋ) (action D hD hfin hP X)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Express the regular-module completion using the coordinate comodule. -/
def regularCompletionCoordinateHomEquiv (X : PairModule.{u} P) :
    letI := cr
    letI := X.coaction
    RegularCompletion D hD hfin hP X ≃ₗ[ℂ] Hom ℂ C C X.V :=
  (regularPairCompactComoduleHomEquiv D hD hfin hP X hC).trans
    (@homPrecompEquiv C C (CompactHecke.algebra D : Type _) X.V
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      (cr) (hr) X.coaction hC (E)
      (CompactHecke.regularDensityEquiv_colinear D hD hfin i₀ h₀ hC))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full regular-module completion commutes, as a vector space, with
tensoring by the contragredient of a finite-dimensional ambient module. -/
def regularCompletionTensorDualEquiv
    (T : PairModule.{u} P) [FiniteDimensional ℂ T.V] (X : PairModule.{u} P) :
    RegularCompletion D hD hfin hP
      ((PairModule.tensorRight (PairModule.finiteDualModule hC T) hC).obj X) ≃ₗ[ℂ]
        (RegularCompletion D hD hfin hP X) ⊗[ℂ] Module.Dual ℂ T.V := by
  let Y := (PairModule.tensorRight (PairModule.finiteDualModule hC T) hC).obj X
  let a := regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC Y
  let b := regularHomTensorDualEquiv T.coaction X.coaction hC
  let d := regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X
  exact a.trans (b.trans (TensorProduct.congr d.symm (LinearEquiv.refl ℂ _)))

end ClassicalFPP.PairHecke
