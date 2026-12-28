import ClassicalFPP.FilteredMixedLinearComparison
import ClassicalFPP.RationalCochainCoefficientChange
import ClassicalFPP.CochainTensorCoefficients
import ClassicalFPP.CochainCoefficientExactness
import ClassicalFPP.TensorColinearFactor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open TauCeti.Comodule WithConv
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option Elab.async false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (X : Representations.{u} Q.ambientPair)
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

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

local notation "Fs" => Q.filteredExteriorSubspace hB hC
local notation "Hs" => Q.filteredExteriorHigher hB hC
local notation "j" => Q.filteredMixedCoefficientInclusion X hB hC
local notation "q" => fun r s ↦ (Hs r s).mkQ.rTensor X.V

local notation "cX" => X.coaction
local notation "cM" => fun r ↦ homComodule (exteriorPowerComodule (Q.transverseRadicalCoaction hB hC) r) cX hB

abbrev filteredMixedTensorCoaction (r : ℕ) (s : ℝ) :
    TauCeti.Comodule ℂ B ((Fs r s) ⊗[ℂ] X.V) :=
  let _ := cD r
  let _ := (F r s).instComodule
  let _ := cX
  tensor ℂ B (Fs r s) X.V

local notation "cS" => Q.filteredMixedTensorCoaction X hB hC

private theorem filteredMixedCoefficientInclusion_colinear (r : ℕ) (s : ℝ) :
    ((j r s).rTensor B).comp (cS r s).coact = (cM r).coact.comp (j r s) := by
  let _ := cD r
  let _ := (F r s).instComodule
  let _ := cX
  let _ := cS r s
  let _ := cM r
  let _ := dualHomComodule (exteriorPowerComodule (Q.transverseRadicalCoaction hB hC) r) cX hB
  let e : Hom ℂ B ((D r) ⊗[ℂ] X.V) ((E r) →ₗ[ℂ] X.V) :=
    ⟨(dualTensorHomEquiv ℂ (E r) X.V).toLinearMap,
      Q.compactRadicalCochainCoefficient_tensor_colinear X hB hC r⟩
  exact (e.comp (Hom.tensorMap (F r s).subtype (Hom.id ℂ B X.V))).map_coact

/-- The mixed cochain map induced by the inclusion of a transverse threshold. -/
def filteredMixedCochainInclusion (a r : ℕ) (s : ℝ) :=
  let _ : TauCeti.Comodule ℂ B ((Fs r s) ⊗[ℂ] X.V) := cS r s
  let _ : TauCeti.Comodule ℂ B (E r →ₗ[ℂ] X.V) := cM r
  let f : Hom ℂ B ((Fs r s) ⊗[ℂ] X.V) (E r →ₗ[ℂ] X.V) :=
    ⟨j r s, Q.filteredMixedCoefficientInclusion_colinear X hB hC r s⟩
  cochainPostcompose (V := (Fs r s) ⊗[ℂ] X.V) (W := E r →ₗ[ℂ] X.V) hB cN
    (cV := cS r s) (cW := cM r) f a

theorem filteredMixedCochainInclusion_injective (a r : ℕ) (s : ℝ) :
    Function.Injective (Q.filteredMixedCochainInclusion X hB hC a r s) := by
  change Function.Injective ((j r s).compAlternatingMapₗ ℂ (M := N) (ι := Fin a))
  exact cochainPostcompose_injective («N» := N) (V := (Fs r s) ⊗[ℂ] X.V)
    (W := E r →ₗ[ℂ] X.V) (j r s)
    (Q.filteredMixedCoefficientInclusion_injective X hB hC r s) a

abbrev filteredMixedQuotientCoaction (r : ℕ) (s : ℝ) :
    TauCeti.Comodule ℂ B (((Fs r s) ⧸ (Hs r s)) ⊗[ℂ] X.V) :=
  let _ := cD r
  let _ := (F r s).instComodule
  let _ := Q.transverseExteriorDualGradeCoaction hB hC r s
  let _ := cX
  tensor ℂ B ((Fs r s) ⧸ (Hs r s)) X.V

local notation "cGs" => Q.filteredMixedQuotientCoaction X hB hC

private theorem filteredMixedCoefficientQuotient_colinear (r : ℕ) (s : ℝ) :
    ((q r s).rTensor B).comp (cS r s).coact = (cGs r s).coact.comp (q r s) := by
  let _ := cD r
  let _ := (F r s).instComodule
  let _ := Q.transverseExteriorDualGradeCoaction hB hC r s
  let _ := cX
  let _ : TauCeti.Comodule ℂ B ((F r s) ⊗[ℂ] X.V) := cS r s
  let _ : TauCeti.Comodule ℂ B (((Fs r s) ⧸ (Hs r s)) ⊗[ℂ] X.V) := cGs r s
  exact (Hom.tensorMap (RationalComodule.quotientMap (H r s)) (Hom.id ℂ B X.V)).map_coact

/-- The mixed cochain map induced by the quotient of a transverse threshold. -/
def filteredMixedCochainQuotient (a r : ℕ) (s : ℝ) :=
  let _ : TauCeti.Comodule ℂ B ((Fs r s) ⊗[ℂ] X.V) := cS r s
  let _ : TauCeti.Comodule ℂ B (((Fs r s) ⧸ (Hs r s)) ⊗[ℂ] X.V) := cGs r s
  let f : Hom ℂ B ((Fs r s) ⊗[ℂ] X.V) (((Fs r s) ⧸ (Hs r s)) ⊗[ℂ] X.V) :=
    ⟨q r s, Q.filteredMixedCoefficientQuotient_colinear X hB hC r s⟩
  cochainPostcompose (V := (Fs r s) ⊗[ℂ] X.V)
    (W := ((Fs r s) ⧸ (Hs r s)) ⊗[ℂ] X.V) hB cN (cV := cS r s) (cW := cGs r s) f a

theorem filteredMixedCochainQuotient_surjective (a r : ℕ) (s : ℝ) :
    Function.Surjective (Q.filteredMixedCochainQuotient X hB hC a r s) := by
  change Function.Surjective ((q r s).compAlternatingMapₗ ℂ (M := N) (ι := Fin a))
  exact LieCochain.cochainPostcompose_surjective («N» := N) (V := (Fs r s) ⊗[ℂ] X.V)
    (W := ((Fs r s) ⧸ (Hs r s)) ⊗[ℂ] X.V) (q r s)
    (LinearMap.rTensor_surjective X.V (Hs r s).mkQ_surjective) a

/-- Evaluation of the cochain inclusion is the coefficient inclusion. -/
theorem filteredMixedCochainInclusion_apply (a r : ℕ) (s : ℝ)
    (f : Cochain N ((Fs r s) ⊗[ℂ] X.V) a) (v : Fin a → N) :
    Q.filteredMixedCochainInclusion X hB hC a r s f v = j r s (f v) := rfl

/-- Evaluation of the cochain quotient is the coefficient quotient. -/
theorem filteredMixedCochainQuotient_apply (a r : ℕ) (s : ℝ)
    (f : Cochain N ((Fs r s) ⊗[ℂ] X.V) a) (v : Fin a → N) :
    Q.filteredMixedCochainQuotient X hB hC a r s f v = q r s (f v) := rfl

end ClassicalFPP.ProperThetaStableParabolic
