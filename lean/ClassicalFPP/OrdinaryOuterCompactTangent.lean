import ClassicalFPP.OrdinaryParameterFamilyMultiplicity
import ClassicalFPP.InducingMultiplicityOne
import ClassicalFPP.OrdinaryParameterMultiplicityOne
import ClassicalFPP.ParameterCompactIdentifications
import ClassicalFPP.OrdinaryEvaluationEquivalence
import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.OrdinaryInductionGeometry
import ClassicalFPP.CartanSplitSpectrum
import ClassicalFPP.SplitAdjointCompactIntersection
import ClassicalFPP.RationalStabilizerTangent
import ClassicalFPP.CartanOrdinaryReciprocity

/-! The compact tangent intersection for the outer ordinary parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta
local notation "N" => J.data.outer.parabolicData

/-- A compact vector in the outer ordinary parabolic centralizes the
split element defining the ordinary inducing Levi. -/
theorem outer_compact_mem_levi (X : (N).parabolic) (hX : X.val ∈ P.k) :
    X.val ∈ G.levi := by
  let _ := G.isCartan
  let H := J.ordinaryGrading
  have hθ : θ H.val = -H.val := by
    rw [← G.theta_include, J.ordinaryGrading_noncompact]
    rfl
  obtain ⟨Y, hY⟩ := J.ordinaryGrading_real
  have hYθ : P.theta Y = -Y := by
    have he : (1 : ℂ) ⊗ₜ[ℝ] P.theta Y = (1 : ℂ) ⊗ₜ[ℝ] (-Y) := by
      simpa only [H, hY, complexificationLieEquiv_tmul, TensorProduct.tmul_neg] using hθ
    simpa [complexificationPart_tmul] using
      congrArg (complexificationPart Complex.reLm) he
  have hs : (N).parabolic ≤ nonnegativeAdjointSubalgebra H.val := by
    rw [J.outer_parabolic]
    change (nonnegativeRootSubalgebra G.cartan H).toSubmodule ≤
      (nonnegativeAdjointSubalgebra H.val).toSubmodule
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun β ↦ iSup_le fun hβ v hv ↦ ?_
    by_cases hv₀ : v = 0
    · exact hv₀ ▸ zero_mem _
    have he : ⁅H.val, v⁆ = β H • v :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hv H
    have him : (β H).im = 0 :=
      P.split_adjoint_eigenvalue_real Y hYθ (β H) v hv₀
        (by simpa only [H, hY] using he)
    have hre : ((β H).re : ℂ) = β H := Complex.ext rfl (by simpa using him.symm)
    apply Submodule.mem_iSup_of_mem ⟨(β H).re, hβ⟩
    exact Module.End.mem_eigenspace_iff.mpr (hre.symm ▸ he)
  have hc : X.val ∈ elementCentralizer H.val :=
    (nonnegativeAdjoint_fixed_iff_commutes θ H.val hθ X.val
      (P.complexificationTheta_fixed hX)).mp (hs X.property)
  exact (congrArg (fun L : LieSubalgebra ℂ g ↦ X.val ∈ L) J.ordinaryGrading_levi).mp hc

/-- The intersection of the parabolic with the compact Lie algebra is
the image of the algebraic tangent of the actual inducing group. -/
theorem outer_tangent_intersection (X : (N).parabolic) (hX : X.val ∈ P.k) :
    X ∈ (N).parabolicPair.inclusion.range := by
  have hr : X.val ∈ P.inclusion.range := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact hX
  obtain ⟨D₀, hD₀⟩ := hr
  change P.inclusion D₀ = X.val at hD₀
  have hz := J.outer_compact_mem_levi X hX
  change ⁅(1 : ℂ) ⊗ₜ[ℝ] G.realSplit, X.val⁆ = 0 at hz
  have hb : ⁅P.inclusion D₀, (1 : ℂ) ⊗ₜ[ℝ] G.realSplit⁆ = 0 := by
    rw [hD₀, ← lie_skew, hz, neg_zero]
  let f := (N).compact
  obtain ⟨E, hE⟩ := exists_rationalStabilizer_tangent_lift f.coordinate
    J.compact_outer_surjective P.adjoint.coact ((1 : ℂ) ⊗ₜ[ℝ] G.realSplit) J.compact_outer_kernel D₀
    ((P.adjoint_differential D₀ _).trans hb)
  have ht : f.tangent E = D₀ := by
    rw [← hE]
    apply tangentFunctional_injective
    exact (f.tangent_eq E).symm.trans (coordinateTangentMap_functional f.coordinate E).symm
  refine ⟨E, Subtype.ext ?_⟩
  exact (DFunLike.congr_fun (N).parabolic_inclusion E).trans
    ((DFunLike.congr_fun f.inclusion_eq E).trans ((congrArg P.inclusion ht).trans hD₀))

/-- Evaluation at the identity identifies the compact multiplicity of
the outer ordinary induction with the multiplicity in the actual
compact restriction of the inducing representation. -/
theorem outer_exists_evaluationEquiv
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : (N).parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
    P.EvaluationIdentifies J.leviPair J.data.outer Z (J.data.outerSplit.character ν) c := by
  exact P.parameter_evaluation_equiv_at J.leviPair J.data.outer hA hspan J.outer_tangent_intersection
    Z (J.data.outerSplit.character ν) (J.data.outerSplit.compact_trivial ν) c

/-- An inducing compact map lifts to the ordinary induction with its
evaluation at the identity prescribed. -/
theorem outer_exists_compactLift
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : (N).parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (N).compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F) :
    P.EvaluationLifts J.leviPair J.data.outer Z (J.data.outerSplit.character ν) c F := by
  exact P.parameter_evaluation_lift_at J.leviPair J.data.outer hA hspan J.outer_tangent_intersection
    Z (J.data.outerSplit.character ν) (J.data.outerSplit.compact_trivial ν) c F hF

/-- The compact multiplicity in ordinary induction equals the inducing
multiplicity computed with any coordinate restriction equal to the
restriction of the chosen parabolic. -/
theorem outer_compactMultiplicity_eq
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : (N).parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] O) (hβ : (N).compact.coordinate = β)
    (Z : Representations.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
    P.MultiplicityAgrees J.leviPair J.data.outer Z (J.data.outerSplit.character ν) β c := by
  exact P.parameter_multiplicity_eq_at J.leviPair J.data.outer hA hspan J.outer_tangent_intersection β hβ
    Z (J.data.outerSplit.character ν) (J.data.outerSplit.compact_trivial ν) c

/-- The specified compact representation has multiplicity one in the
outer ordinary induction at every continuous parameter. -/
def HasOuterCompactMultiplicityOne
    (Z : Representations.{u} J.leviPair) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) : Prop :=
  P.HasParameterFamilyMultiplicityOne J.leviPair J.data.outer Z J.data.outerSplit.character c

set_option diagnostics true in
/-- Multiplicity one for the inducing compact restriction gives
multiplicity one throughout the ordinary family. -/
theorem hasOuterCompactMultiplicityOne_of_inducing
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : (N).parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] O) (hβ : (N).compact.coordinate = β)
    (Z : Representations.{u} J.leviPair) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U)
    (h : CartanPair.InducingMultiplicityOne J.leviPair β Z c) :
    J.HasOuterCompactMultiplicityOne Z c :=
  P.parameter_family_multiplicity_one J.leviPair J.data.outer hA hspan J.outer_tangent_intersection
    β hβ Z J.data.outerSplit.character J.data.outerSplit.compact_trivial c h

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
