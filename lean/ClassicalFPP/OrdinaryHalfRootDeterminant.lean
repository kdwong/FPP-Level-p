import ClassicalFPP.ExternalDiscreteSeriesInduction
import ClassicalFPP.ComplexRootSpaceDeterminant
import ClassicalFPP.RationalPoints
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Evaluation of the actual SR--V compensating determinant character
as the product of the compact scalars on its selected root lines. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace ClassicalFPP.OrdinaryInduction.SRV.HalfRootData

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} {I : InductionGeometry G O T}
  (K : HalfRootData I)

/-- The scalar calculation concerns the given actual adjoint coaction
and the literal embedding in HalfRootData. Thus the determinant in the
conclusion is precisely tau, including its finite components. -/
theorem tau_atPoint_eq_prod
    (p : T →ₐ[ℂ] ℂ) (c : K.chosen → ℂ)
    (hscalar : ∀ (beta : K.chosen) (v : ℂ ⊗[ℝ] g₀),
      v ∈ rootSpace G.cartan (beta.val.1 : G.cartan → ℂ) →
      atPoint (p.comp I.cartanRestriction.toAlgHom) P.adjoint v = c beta • v) :
    p (K.tau.value : T) = ∏ beta : K.chosen, c beta := by
  letI := G.isCartan
  let V := LinearMap.range K.embedding
  let e := LinearEquiv.ofInjective K.embedding K.embedding_injective
  let L := atPoint p K.halfModule.coaction
  let U : Module.End ℂ V := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  have hV : V = ⨆ beta : K.chosen,
      (rootSpace G.cartan (beta.val.1 : G.cartan → ℂ)).toSubmodule := by
    rw [show V = LinearMap.range K.embedding from rfl, K.embedding_range]
    simp only [iSup_subtype]
  have hinter (v : K.halfModule.V) :
      K.embedding (L v) =
        atPoint (p.comp I.cartanRestriction.toAlgHom) P.adjoint (K.embedding v) := by
    have h := atPoint_natural p K.embedding K.embedding_coaction v
    rw [SectionFour.pairCoordinate_corestrict_atPoint] at h
    exact h.symm
  have hU (beta : K.chosen) (v : V)
      (hv : (v : ℂ ⊗[ℝ] g₀) ∈ rootSpace G.cartan (beta.val.1 : G.cartan → ℂ)) :
      U v = c beta • v := by
    apply Subtype.ext
    have hev : K.embedding (e.symm v) = v.val :=
      congrArg Subtype.val (e.apply_symm_apply v)
    change K.embedding (L (e.symm v)) = c beta • v.val
    rw [hinter, hev]
    exact hscalar beta v.val hv
  have hd := det_eq_prod_of_complex_rootSpace_scalars G.cartan
    (fun beta : K.chosen ↦ beta.val) Subtype.val_injective V hV U c hU
  dsimp only [U] at hd
  rw [LinearMap.det_conj] at hd
  have htau : p (K.tau.value : T) = LinearMap.det L := by
    change p (pairDeterminantCoefficient K.halfModule ^ 1) = _
    rw [pow_one]
    exact (det_atPoint p K.halfModule.coaction).symm
  exact htau.trans hd

end ClassicalFPP.OrdinaryInduction.SRV.HalfRootData
