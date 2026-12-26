import ClassicalFPP.CompactNilradicalMixedCoefficientFiltration
import ClassicalFPP.CochainTensorCoefficients
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open TauCeti.Comodule WithConv
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (X : GKModule.{u} Q.ambientPair)
  (hB : AlgebraicPointsSeparate B) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r T
local notation "D" => fun r ↦ Module.Dual ℂ (E r)
local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "F" => fun r s ↦ Q.transverseExteriorDualSpectralSubcomodule hB hC r
  {z : ℂ | s ≤ z.re}
local notation "H" => Q.transverseExteriorDualHigherSubmodule hB hC
local notation "A" => Q.compactRadical_transverseExteriorDualAction
local notation "Act" => (X.action.comp (Q.u.incl.comp (N).incl)).toLinearMap
local notation "br" => (LieAlgebra.ad ℂ N).toLinearMap

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

abbrev filteredExteriorSubspace (r : ℕ) (s : ℝ) : Submodule ℂ (D r) :=
  let _ := cD r
  (F r s).carrier

local notation "Fs" => Q.filteredExteriorSubspace hB hC

abbrev filteredExteriorHigher (r : ℕ) (s : ℝ) : Submodule ℂ (Fs r s) :=
  let _ := cD r
  let _ := (F r s).instComodule
  (H r s).carrier

local notation "Hs" => Q.filteredExteriorHigher hB hC

/-- The ambient coefficient with the transverse dual exterior factor
restricted to the part of grading at least the given real degree. -/
def filteredMixedCoefficientInclusion (r : ℕ) (s : ℝ) :
    (Fs r s) ⊗[ℂ] X.V →ₗ[ℂ] ((E r) →ₗ[ℂ] X.V) :=
  (dualTensorHomEquiv ℂ (E r) X.V).toLinearMap.comp ((Fs r s).subtype.rTensor X.V)

theorem filteredMixedCoefficientInclusion_injective (r : ℕ) (s : ℝ) :
    Function.Injective (Q.filteredMixedCoefficientInclusion X hB hC r s) :=
  (dualTensorHomEquiv ℂ (E r) X.V).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := X.V)
      (Fs r s).subtype (Fs r s).subtype_injective)

private def linearActionOfIntertwining
    {Lsrc S Vtgt : Type*} [AddCommGroup Lsrc] [Module ℂ Lsrc]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup Vtgt] [Module ℂ Vtgt]
    (j : S →ₗ[ℂ] Vtgt) (hj : Function.Injective j)
    (a : Lsrc →ₗ[ℂ] Module.End ℂ Vtgt) (f : Lsrc → Module.End ℂ S)
    (hf : ∀ x v, j (f x v) = a x (j v)) :
    Lsrc →ₗ[ℂ] Module.End ℂ S where
  toFun := f
  map_add' x y := by
    apply LinearMap.ext
    intro v
    apply hj
    simp only [LinearMap.add_apply, hf, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    apply hj
    simp only [LinearMap.smul_apply, hf, map_smul, RingHom.id_apply]

private def filteredMixedEnd (r : ℕ) (s : ℝ) (x : N) : Module.End ℂ ((Fs r s) ⊗[ℂ] X.V) :=
  Classical.choose (Q.compactRadicalCochainCoefficient_filtration_action X hB hC r s x)

local notation "j" => Q.filteredMixedCoefficientInclusion X hB hC
local notation "q" => fun r s ↦ (Hs r s).mkQ.rTensor X.V

private theorem filteredMixedEnd_spec (r : ℕ) (s : ℝ) (x : N) :
    (j r s).comp (Q.filteredMixedEnd X hB hC r s x) =
        (Q.compactRadicalCochainCoefficient X r x).comp (j r s) ∧
      (q r s).comp (Q.filteredMixedEnd X hB hC r s x) =
        ((Act x).lTensor ((Fs r s) ⧸ (Hs r s))).comp (q r s) :=
  Classical.choose_spec (Q.compactRadicalCochainCoefficient_filtration_action X hB hC r s x)

/-- The induced action of the compact nilradical on the filtered mixed
coefficient. Its quotient action is solely on the ambient factor. -/
def filteredMixedCoefficientAction (r : ℕ) (s : ℝ) :
    N →ₗ[ℂ] Module.End ℂ ((Fs r s) ⊗[ℂ] X.V) :=
  linearActionOfIntertwining (j r s) (Q.filteredMixedCoefficientInclusion_injective X hB hC r s)
    (Q.compactRadicalCochainCoefficient X r).toLinearMap (Q.filteredMixedEnd X hB hC r s)
    (fun x v ↦ LinearMap.congr_fun (Q.filteredMixedEnd_spec X hB hC r s x).1 v)

local notation "d" => Q.filteredMixedCoefficientAction X hB hC

theorem filteredMixedCoefficientInclusion_action (r : ℕ) (s : ℝ) (x : N) (z : (Fs r s) ⊗[ℂ] X.V) :
    j r s (d r s x z) = Q.compactRadicalCochainCoefficient X r x (j r s z) :=
  LinearMap.congr_fun (Q.filteredMixedEnd_spec X hB hC r s x).1 z

theorem filteredMixedCoefficientQuotient_action (r : ℕ) (s : ℝ) (x : N) :
    (q r s).comp (d r s x) = ((Act x).lTensor ((Fs r s) ⧸ (Hs r s))).comp (q r s) :=
  (Q.filteredMixedEnd_spec X hB hC r s x).2

end ClassicalFPP.ProperThetaStableParabolic
