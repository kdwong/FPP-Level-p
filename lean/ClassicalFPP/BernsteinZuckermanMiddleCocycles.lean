import ClassicalFPP.BernsteinZuckermanCompactMultiplicity
import ClassicalFPP.CompactLeviUntwistedCycles
import ClassicalFPP.ZuckermanRelativeCocycleEvaluation
import ClassicalFPP.ZuckermanRelativeTensorProjection

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor
  bernsteinCompactHomIsoRelativeHomology zuckermanCompactHomIsoRelativeCohomology
  compactLeviRelativeHomologyIsoCohomologyUntwisted relativePairTensorCochainIso
  zuckermanCompactHomIsoProjective compactLeviUntwistedDualityCyclesMap
  projectiveHomologyIsoExt injectiveHomologyIsoExt zuckermanDerivedHomIso

universe u
variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "hCred" => CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
local notation "hBred" => CompactHecke.isLinearlyReductive_of_coalgebra_decomposition S hS j₀ hj₀ hB
local notation "l" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hl" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "h₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀

local instance compactInjectives : EnoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
  enoughInjectives hM

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (V : Representations.{u} (Q.compactLieAtLeviGroup hC))
  (I : CategoryTheory.InjectiveResolution V)
  (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
      (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
    ≃ₗ[ℂ] ℂ)

local notation "Tr" => restrictCompact (r) T
local instance restrictedCompactFinite : FiniteDimensional ℂ (Tr).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "Y" => Functor.obj (tensorRight (finiteDualModule hB (Tr)) hB) V
local notation "K" => compactPairRelativeChainComplex (H) (MPair) (HPair) hM hi hB (Y)
local notation "L" => relativePairCochainComplex (H) (MPair) (HPair) hM hi hB hinc hder (Y) hH
local notation "J" => ProjectiveResolution.of V
local notation "JT" => relativePairProjectiveResolutionTensor (H) (MPair) (HPair) hM hi hB hinc hder hH hBred (Tr)
local notation "M" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (JT)) ℂ V
local notation "BK" => bernsteinDerived D hD hDfin S hS hSfin (r) hK hM Q.degree
local notation "RK" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "b" => bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
  hK hM hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) hi hinc hder hH (l) hl h₁ V (J) Q.degree
local notation "c" => zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
  hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred T V (I) Q.degree
local notation "p" => zuckermanCompactHomIsoProjective hK hM (r) (P.compactLiePair_full hC) hCred T V (I) (JT) Q.degree
local notation "e" => Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
  i₀ h₀ j₀ hj₀ T V ε
local notation "m" => Q.compactLeviRelativeHomologyIsoCohomologyUntwisted hC hB S hS j₀ hj₀ (Y) ε
local notation "d" => Q.compactLeviUntwistedDualityCyclesMap hC hB S hS j₀ hj₀ (Y) ε
local notation "t" => relativePairTensorCochainIso (H) (MPair) (HPair) hM hi hB hinc hder hH hBred (Tr) V
local notation "N" => injectiveExtCochains (R := ℂ) (I) (Tr)
local notation "Γ" => zuckermanFunctor (Q := (MPair)) hK Q.restriction.toCoalgHom.toLinearMap
local notation "IC" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (CategoryTheory.InjectiveResolution.cocomplex (I))

set_option backward.isDefEq.respectTransparency false in
/-- The actual middle comparison is represented by complementary contraction of
a left relative cycle, followed by the inverse standard tensor--Hom comparison. -/
theorem exists_bernsteinZuckermanMiddle_projective_cycle_of_relative_cycle :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    ∀ (f : T ⟶ (BK).obj V) (ξ : (K).cycles Q.degree),
    (b).hom f = (K).homologyπ Q.degree ξ →
    ∃ θ : (M).cycles Q.degree,
      (p).hom ((e).hom f) = (M).homologyπ Q.degree θ ∧
      (M).iCycles Q.degree θ =
        (t).inv.f Q.degree ((L).iCycles Q.degree ((d) ξ)) := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  intro f ξ hξ
  let γ := (d) ξ
  let θ := HomologicalComplex.cyclesMap (t).inv Q.degree γ
  have he : (e).hom ≫ (c).hom = (b).hom ≫ (m).hom := by
    let I₀ := CategoryTheory.InjectiveResolution.of V
    let c₀ := zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
      hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred T V I₀ Q.degree
    have hc : (c).hom = c₀.hom := zuckermanCompactHomIsoRelativeCohomology_resolution
      (H) (MPair) (HPair) hM hi hB hinc hder hH hBred (r) T hK
      (P.compactLiePair_full hC) hCred V I I₀ Q.degree
    rw [hc]
    change (((b).hom ≫ (m).hom) ≫ c₀.inv) ≫ c₀.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hγ : (c).hom ((e).hom f) = (L).homologyπ Q.degree γ := by
    have hc := congrArg (fun F ↦ F f) he
    have hd := congrArg (fun F ↦ F ξ)
      (Q.compactLeviUntwistedDualityCyclesMap_homologyπ hC hB S hS j₀ hj₀ (Y) ε)
    exact (hc.trans (congrArg (m).hom hξ)).trans hd.symm
  refine ⟨θ, ?_, ?_⟩
  · have hp : (p).hom ≫ HomologicalComplex.homologyMap (t).hom Q.degree = (c).hom := by
      unfold zuckermanCompactHomIsoRelativeCohomology
      rfl
    apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap (t).hom Q.degree)).mp inferInstance
    have hθ := (congrArg (fun F ↦ F γ) (HomologicalComplex.homologyπ_naturality (t).inv Q.degree)).symm
    change HomologicalComplex.homologyMap (t).hom Q.degree ((p).hom ((e).hom f)) = _
    have hc := congrArg (fun F ↦ F ((e).hom f)) hp
    exact (hc.trans hγ).trans
      ((congrArg (HomologicalComplex.homologyMap (t).hom Q.degree) hθ).trans
        (by
          simpa only [HomologicalComplex.homologyMapIso, ModuleCat.comp_apply, ModuleCat.id_apply] using
            congrArg (fun F ↦ F ((L).homologyπ Q.degree γ))
              (HomologicalComplex.homologyMapIso (t) Q.degree).inv_hom_id)).symm
  · exact congrArg (fun F ↦ F γ) (HomologicalComplex.cyclesMap_i (t).inv Q.degree)

set_option maxHeartbeats 650000 in
/-- Every actual middle-comparison image has a projective representative obtained
from a relative cycle by the specified determinant contraction. -/
theorem exists_bernsteinZuckermanMiddle_projective_cycle :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    ∀ f : T ⟶ (BK).obj V,
    ∃ (ξ : (K).cycles Q.degree) (θ : (M).cycles Q.degree),
      (b).hom f = (K).homologyπ Q.degree ξ ∧
      (p).hom ((e).hom f) = (M).homologyπ Q.degree θ ∧
      (M).iCycles Q.degree θ =
        (t).inv.f Q.degree ((L).iCycles Q.degree ((d) ξ)) := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  intro f
  obtain ⟨ξ, hξ⟩ := (ModuleCat.epi_iff_surjective ((K).homologyπ Q.degree)).mp inferInstance ((b).hom f)
  obtain ⟨θ, hθ, ht⟩ := Q.exists_bernsteinZuckermanMiddle_projective_cycle_of_relative_cycle
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T V I ε f ξ hξ.symm
  exact ⟨ξ, θ, hξ.symm, hθ, ht⟩

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant-contraction representative of the actual middle comparison
and every prescribed counit representative define the same ordinary Ext class. -/
theorem exists_bernsteinZuckermanMiddle_counit_ext :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin hM
    ∀ f : T ⟶ (BK).obj V,
    letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
        (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
    ∀ (β : T ⟶ (IC).cycles Q.degree),
      β ≫ (IC).homologyπ Q.degree =
        ((e).hom f) ≫ ((I).isoRightDerivedObj (Γ) Q.degree).hom →
      ∃ (ξ : (K).cycles Q.degree) (θ : (M).cycles Q.degree) (α : (N).cycles Q.degree),
        (b).hom f = (K).homologyπ Q.degree ξ ∧
        (p).hom ((e).hom f) = (M).homologyπ Q.degree θ ∧
        (M).iCycles Q.degree θ = (t).inv.f Q.degree ((L).iCycles Q.degree ((d) ξ)) ∧
        (N).iCycles Q.degree α = (restrictCompactFunctor (r)).map (β ≫ (IC).iCycles Q.degree) ≫
          (restrictCompactZuckermanAdjunction (r) hK).counit.app ((I).cocomplex.X Q.degree) ∧
        (projectiveHomologyIsoExt (R := ℂ) (JT) V Q.degree).hom ((M).homologyπ Q.degree θ) =
          (injectiveHomologyIsoExt (R := ℂ) (I) (Tr) Q.degree).hom ((N).homologyπ Q.degree α) := by
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  intro f
  letI : HasExt.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    @hasExt_of_enoughInjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} (Q.compactLieAtLeviGroup hC)))) _
  intro β hβ
  obtain ⟨ξ, θ, hξ, hθ, ht⟩ := Q.exists_bernsteinZuckermanMiddle_projective_cycle
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ T V I ε f
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC) hCred T
  obtain ⟨α, hα, hiα⟩ := exists_zuckermanDerivedHomIso_cocycle (r) hK hM T V (I) Q.degree
    ((e).hom f) β hβ
  refine ⟨ξ, θ, α, hξ, hθ, ht, hiα, ?_⟩
  let a := projectiveHomologyIsoExt (R := ℂ) (JT) V Q.degree
  let z := injectiveHomologyIsoExt (R := ℂ) (I) (Tr) Q.degree
  let q := zuckermanDerivedHomIso hK hM (r) T V (I) Q.degree
  have hp : (p).hom ≫ a.hom = q.hom ≫ z.hom := by
    unfold zuckermanCompactHomIsoProjective zuckermanCompactHomIsoExt
    change ((q.hom ≫ z.hom) ≫ a.inv) ≫ a.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg a.hom hθ.symm).trans
    ((congrArg (fun F ↦ F ((e).hom f)) hp).trans (congrArg z.hom hα))

end ClassicalFPP.ProperThetaStableParabolic
