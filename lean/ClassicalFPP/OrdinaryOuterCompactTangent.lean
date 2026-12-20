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
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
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
    (Z : PairModule.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
    let S := J.data.ordinaryFrom Z ν
    letI := c
    letI := S.coaction
    letI : TauCeti.Comodule ℂ O U := TauCeti.Comodule.Corestrict (N).compact.coordinate.toCoalgHom
    letI := Z.coaction
    ∃ F : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ O U Z.V,
      ∀ f x, F f x = J.data.outer.parameterEvaluation P.preservesBracket
        (J.data.outerSplit.character ν) Z (f x) := by
  intro S
  let χ := J.data.outerSplit.character ν
  let W := pairCharacterTwist χ (J.data.outer.inflationFunctor.obj Z)
  let _ := c
  let _ := S.coaction
  let _ : TauCeti.Comodule ℂ O U := TauCeti.Comodule.Corestrict (N).compact.coordinate.toCoalgHom
  let e := J.data.outer.parameterEvaluationCompactHom P.preservesBracket χ Z c
  have hb := P.ordinaryParameterEvaluation_bijective J.leviPair J.data.outer hA hspan
    (J.outer_tangent_intersection) χ Z c
  have he : ∃ F : letI := W.coaction
        TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ O U W.V,
      ∀ f x, F f x = J.data.outer.parameterEvaluation P.preservesBracket χ Z (f x) :=
    ⟨LinearEquiv.ofBijective e hb, fun _ _ ↦ rfl⟩
  have hc : W.coaction = Z.coaction :=
    J.data.outer.parameterFibre_coaction_eq χ Z (J.data.outerSplit.compact_trivial ν)
  rw [hc] at he
  exact he

/-- An inducing compact map lifts to the ordinary induction with its
evaluation at the identity prescribed. -/
theorem outer_exists_compactLift
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : (N).parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : PairModule.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (N).compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F) :
    let S := J.data.ordinaryFrom Z ν
    ∃ f : U →ₗ[ℂ] S.V, f.rTensor (ℂ ⊗[ℝ] A₀) ∘ₗ c.coact = S.coact ∘ₗ f ∧
      (J.data.outer.parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z).comp f = F := by
  intro S
  let _ := c
  let _ := S.coaction
  let _ := corestrictRationalComodule (N).compact.coordinate.toCoalgHom c
  let _ := Z.coaction
  let F₀ : TauCeti.Comodule.Hom ℂ O U Z.V := ⟨F, hF⟩
  obtain ⟨E, hE⟩ := J.outer_exists_evaluationEquiv hA hspan Z ν c
  let I := E.symm F₀
  refine ⟨I.toLinearMap, I.map_coact, LinearMap.ext fun x ↦ ?_⟩
  exact (hE I x).symm.trans (congrArg (fun H : TauCeti.Comodule.Hom ℂ O U Z.V ↦ H x) (E.apply_symm_apply F₀))

/-- The compact multiplicity in ordinary induction equals the inducing
multiplicity computed with any coordinate restriction equal to the
restriction of the chosen parabolic. -/
theorem outer_compactMultiplicity_eq
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : (N).parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] O) (hβ : (N).compact.coordinate = β)
    (Z : PairModule.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) :
    let S := J.data.ordinaryFrom Z ν
    letI := c
    letI := S.coaction
    letI := corestrictRationalComodule β.toCoalgHom c
    letI := Z.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V) =
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ O U Z.V) := by
  have h := J.outer_exists_evaluationEquiv hA hspan Z ν c
  rw [hβ] at h
  obtain ⟨E, _⟩ := h
  exact E.finrank_eq

/-- The specified compact representation has multiplicity one in the
outer ordinary induction at every continuous parameter. -/
def HasOuterCompactMultiplicityOne
    (Z : PairModule.{u} J.leviPair) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) : Prop :=
  ∀ ν : Module.Dual ℂ G.splitSpace,
    let S := J.data.ordinaryFrom Z ν
    letI := c
    letI := S.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V) = 1

/-- Multiplicity one for the inducing compact restriction gives
multiplicity one throughout the ordinary family. -/
theorem hasOuterCompactMultiplicityOne_of_inducing
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : (N).parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (β : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] O) (hβ : (N).compact.coordinate = β)
    (Z : PairModule.{u} J.leviPair) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U)
    (h : letI := corestrictRationalComodule β.toCoalgHom c
         letI := Z.coaction
         Module.finrank ℂ (TauCeti.Comodule.Hom ℂ O U Z.V) = 1) :
    J.HasOuterCompactMultiplicityOne Z c := by
  intro ν
  exact (J.outer_compactMultiplicity_eq hA hspan β hβ Z ν c).trans h

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
