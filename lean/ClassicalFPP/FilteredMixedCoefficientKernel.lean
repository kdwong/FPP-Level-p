import ClassicalFPP.FilteredMixedLinearComparison
import ClassicalFPP.GradedNilradicalThresholdFiltration

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.ProperThetaStableParabolic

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
local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "Fs" => Q.filteredExteriorSubspace hB hC
local notation "Hs" => Q.filteredExteriorHigher hB hC
local notation "j" => Q.filteredMixedCoefficientInclusion X hB hC

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

private theorem mem_range_comp_rTensor_of_exact
    {V W Y Z : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    {K : Submodule ℂ V} (i : V →ₗ[ℂ] W)
    (f : W ⊗[ℂ] Y →ₗ[ℂ] Z) {z : V ⊗[ℂ] Y}
    (hz : K.mkQ.rTensor Y z = 0) :
    f (i.rTensor Y z) ∈ (f.comp ((i.comp K.subtype).range.subtype.rTensor Y)).range := by
  obtain ⟨t, ht⟩ := (rTensor_exact Y (LinearMap.exact_subtype_mkQ K) K.mkQ_surjective z).mp hz
  rw [LinearMap.range_comp, ← LinearMap.rTensor_range]
  exact ⟨(i.comp K.subtype).rTensor Y t, LinearMap.mem_range_self _ _,
    congrArg f (by rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ht])⟩

/-- A coefficient in the kernel of the weak-threshold quotient has image
in the strict threshold of the ambient mixed coefficient. -/
theorem filteredMixedCoefficient_mem_strictThreshold_of_quotient_zero
    (r : ℕ) (s : ℝ) (z : (Fs r s) ⊗[ℂ] X.V)
    (hz : (Hs r s).mkQ.rTensor X.V z = 0) :
    j r s z ∈ Q.gradedNilradicalThresholdCoefficient hB X hC r
      ((Q.transverseExteriorDualRealDegrees r).filter (fun t ↦ s < t)) := by
  let _ := cD r
  let g := (Fs r s).subtype.comp (Hs r s).subtype
  have hg : g.range =
      (Q.transverseExteriorDualSpectralSubcomodule hB hC r {z : ℂ | s < z.re}).toSubmodule := by
    unfold g
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact Q.transverseExteriorDualHigher_image hC hB r s
  let f := (dualTensorHomEquiv ℂ (E r) X.V).toLinearMap
  let M (K : Submodule ℂ (Module.Dual ℂ (E r))) := (f.comp (K.subtype.rTensor X.V)).range
  have he : Q.gradedNilradicalThresholdCoefficient hB X hC r
      ((Q.transverseExteriorDualRealDegrees r).filter (fun t ↦ s < t)) = M g.range :=
    (Q.gradedNilradicalThresholdCoefficient_filter hB X hC r (fun t ↦ s < t)).trans
      (congrArg M hg.symm)
  let z' := f ((Fs r s).subtype.rTensor X.V z)
  have hz' : z' ∈ M g.range := mem_range_comp_rTensor_of_exact (Fs r s).subtype f hz
  exact (congrArg (fun K : Submodule ℂ (E r →ₗ[ℂ] X.V) ↦ z' ∈ K) he).mpr hz'

end ClassicalFPP.ProperThetaStableParabolic
