import ClassicalFPP.TransverseExteriorThresholds
import ClassicalFPP.NilradicalGradedSurvival
import ClassicalFPP.CochainTensorCoefficients
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} {U : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r T
local notation "D" => fun r ↦ Module.Dual ℂ (E r)
local notation "G" => Q.gradedNilradicalMultiplicity hB X hC U
local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "F" => Q.transverseExteriorDualSpectralSubcomodule hB hC
local notation "L" => Q.transverseExteriorDualRealDegrees

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

private abbrev transverseDegreesSubmodule (r : ℕ) (J : Finset ℝ) : Submodule ℂ (D r) :=
  let _ := cD r
  (F r {z : ℂ | z.re ∈ J}).toSubmodule

/-- A mixed coefficient belongs to the filtration if its dual exterior
factor lies in the sum of the eigenspaces indexed by the specified real degrees. -/
def gradedNilradicalThresholdCoefficient (r : ℕ) (J : Finset ℝ) :
    Submodule ℂ (E r →ₗ[ℂ] X.V) :=
  LinearMap.range ((dualTensorHomEquiv ℂ (E r) X.V).toLinearMap.comp
    ((Q.transverseDegreesSubmodule hB hC r J).subtype.rTensor X.V))

local notation "S" => Q.gradedNilradicalThresholdCoefficient hB X hC

/-- The filtration on rational multiplicity cochains obtained by restricting
the mixed coefficients in each cochain value. -/
def gradedNilradicalThresholdFiltration (a r : ℕ) (J : Finset ℝ) : Submodule ℂ (G a r) where
  carrier := {f | ∀ (u : U) (v : Fin a → N), f u v ∈ S r J}
  zero_mem' := fun _ _ ↦ (S r J).zero_mem
  add_mem' hf hg := fun u v ↦ (S r J).add_mem (hf u v) (hg u v)
  smul_mem' c _ hf := fun u v ↦ (S r J).smul_mem c (hf u v)

/-- Selecting a real predicate among the actual degrees gives the coefficient
subspace obtained by imposing the predicate on all grading eigenvalues. -/
theorem gradedNilradicalThresholdCoefficient_filter (r : ℕ) (p : ℝ → Prop) [DecidablePred p] :
    let _ := cD r
    S r ((L r).filter p) = LinearMap.range
      ((dualTensorHomEquiv ℂ (E r) X.V).toLinearMap.comp
        ((F r {z : ℂ | p z.re}).toSubmodule.subtype.rTensor X.V)) := by
  let _ := cD r
  exact congrArg (fun K : Submodule ℂ (D r) ↦
    ((dualTensorHomEquiv ℂ (E r) X.V).toLinearMap.comp (K.subtype.rTensor X.V)).range)
    (Q.transverseExteriorDualSpectral_filter hC hB r p)

theorem gradedNilradicalThresholdCoefficient_top (r : ℕ) : S r (L r) = ⊤ := by
  classical
  let _ := cD r
  have hs : Q.transverseDegreesSubmodule hB hC r (L r) = ⊤ := by
    have h := Q.transverseExteriorDualSpectral_filter hC hB r (fun _ ↦ True)
    rw [Finset.filter_true] at h
    unfold transverseDegreesSubmodule
    rw [h, Q.transverseExteriorDualSpectralSubcomodule_toSubmodule hB hC]
    simpa only [iSup_pos, Set.mem_ofPred_eq] using Q.transverseExteriorDualGrading_diagonalizable r
  apply LinearMap.range_eq_top.mpr
  apply (dualTensorHomEquiv ℂ (E r) X.V).surjective.comp
  apply LinearMap.rTensor_surjective
  intro v
  exact ⟨⟨v, hs.symm ▸ Submodule.mem_top⟩, rfl⟩

theorem gradedNilradicalThresholdCoefficient_bot (r : ℕ) : S r ∅ = ⊥ := by
  classical
  let _ := cD r
  have hs : Q.transverseDegreesSubmodule hB hC r ∅ = ⊥ := by
    unfold transverseDegreesSubmodule
    rw [Q.transverseExteriorDualSpectralSubcomodule_toSubmodule hB hC]
    simp
  apply eq_bot_iff.mpr
  rintro _ ⟨x, rfl⟩
  have hj : (Q.transverseDegreesSubmodule hB hC r ∅).subtype = 0 := by
    apply LinearMap.ext
    intro v
    have hv : v.val ∈ (⊥ : Submodule ℂ (D r)) := hs ▸ v.property
    change v.val = 0
    simpa only [Submodule.mem_bot] using hv
  simp [hj]

theorem gradedNilradicalThresholdFiltration_top (a r : ℕ) :
    Q.gradedNilradicalThresholdFiltration hB X hC (U := U) a r (L r) = ⊤ := by
  apply top_unique
  intro f _ u v
  rw [Q.gradedNilradicalThresholdCoefficient_top hB X hC]
  exact Submodule.mem_top

theorem gradedNilradicalThresholdFiltration_bot (a r : ℕ) :
    Q.gradedNilradicalThresholdFiltration hB X hC (U := U) a r ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  let _ := Q.gradedNilradicalCochainCoaction hB X hC a r
  apply Hom.ext
  intro u
  apply AlternatingMap.ext
  intro v
  have hv := hf u v
  rw [Q.gradedNilradicalThresholdCoefficient_bot hB X hC, Submodule.mem_bot] at hv
  exact hv

end ClassicalFPP.ProperThetaStableParabolic
