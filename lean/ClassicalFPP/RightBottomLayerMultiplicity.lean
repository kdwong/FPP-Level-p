import ClassicalFPP.CompactBottomLayerRelativeGrading
import ClassicalFPP.BernsteinCompactRelativeIsomorphism
import ClassicalFPP.BernsteinZuckermanCompactMultiplicity
import ClassicalFPP.BottomLayerCoinducedKernelGrading
import ClassicalFPP.CoinducedLowestGrading
import ClassicalFPP.ZuckermanHomotopy

noncomputable section

open CategoryTheory CategoryTheory.Limits WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.PairHecke ClassicalFPP.LieCochain
open scoped TensorProduct ZeroObject

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "H" => Q.compactLeviTangent hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "r" => Q.compactLiePairRestriction hC
local notation "ResM" => restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
  (Q.compactLieAtLeviGroup_adjoint hC)
local notation "ResK" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
  (P.compactLiePair_adjoint hC)
local notation "RK" => zuckermanDerived (hK) (hM) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "Wq" => P.k ⧸ (H).toSubmodule
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "c" => quotientAdjointComodule (H) (MPair) (HPair) (hi) hB


private theorem rightDerived_compactHom_map_isIso_of_relativeChainMap
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ Wq) Wq) ≃ₗ[ℂ] ℂ)
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    {Y V : Representations.{u} MPair} (i : Y ⟶ V)
    (hchain : letI : FiniteDimensional ℂ (restrictCompact r T).V :=
        inferInstanceAs (FiniteDimensional ℂ T.V)
      let Td := finiteDualModule hB (restrictCompact r T)
      IsIso (compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) (hM) (hi) hB
        ((tensorRight Td hB).map i))) :
    IsIso (((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((RK).map i)) := by
  letI : EnoughProjectives (Representations.{u} MPair) := PairHecke.enoughProjectives S hS hSfin (hM)
  let BK := bernsteinDerived D₀ hD hDfin S hS hSfin r (hK) (hM) Q.degree
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let ℓ := CompactHecke.localUnit S hS (Singleton.singleton j₀)
  have h : IsIso (F.map (BK.map i)) :=
    bernsteinCompactHom_map_isIso_of_relativeChainMap D₀ hD hDfin S hS hSfin r (hK) (hM)
      hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) (Q.compactLeviTangentPair_adjoint hC hB)
      (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC)
      (Q.compactLeviTangentPair_full hC hB) ℓ (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
      (CompactHecke.integralAtTrivial_one S hS j₀ hj₀) i Q.degree hchain
  obtain ⟨E, _⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso D₀ hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  have hNat : F.map (BK.map i) ≫ F.map (E.hom.app V) =
      F.map (E.hom.app Y) ≫ F.map ((RK).map i) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg F.map (E.hom.naturality i)
  exact IsIso.of_isIso_fac_left hNat.symm


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4500 in
/-- The right bottom-layer map identifies the multiplicity spaces of the
corresponding highest weights. The calculation uses only the lowest
grading of the normalized parabolic comparison. -/
theorem rightBottomLayer_compactHom_map_isIso_of_grading_le
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ Wq) Wq) ≃ₗ[ℂ] ℂ)
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hscalar : ∀ x, (Q.normalizedLevi Z).action Q.gradingInLevi x = s • x)
    (μ : C.Weight)
    (hs : (μ C.compactGrading).re +
      (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re ≤ s.re)
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    IsIso (((linearCoyoneda ℂ _).obj (Opposite.op T)).map
      (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)) := by
  let _ : EnoughProjectives (Representations.{u} MPair) := PairHecke.enoughProjectives S hS hSfin (hM)
  let U := Q.oppositeInducedCompactSubmodule hC Z
  let V := (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)
  let i : U.asGK ⟶ V := Q.compactBottomLayerCoefficientToCoinduced hC Z
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let _ : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let Td := finiteDualModule hB (restrictCompact r T)
  let t := C.tangent C.compactGrading
  obtain ⟨hY, _, hlow⟩ := Q.normalizedCoinduced_lowest_grading Z t
    C.ambient_inclusion_tangent_compactGrading s hscalar
  have hV : V.coaction = (Q.normalizedCoinduced.{u, u, u} Z).coaction :=
    inflate_coaction P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC) (Q.normalizedCoinduced.{u, u, u} Z)
  rw [← hV] at hY hlow
  have hkernel := Q.compactBottomLayerCoefficientToCoinduced_kernel_grading hC Z t
    C.ambient_inclusion_tangent_compactGrading s hscalar
  have hchain : IsIso (compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) (hM) (hi) hB
      ((tensorRight Td hB).map i)) := by
    refine compactPairRelativeTensorChainMap_isIso_of_kernel_weight_bound (H) (MPair) (HPair)
      (hM) (hi) hB (hinc) (hder) (hH) S hS j₀ hj₀ t i Td s.re hY ?_ hkernel
      (fun n ↦ (C.fixedExteriorTensor_grading_bound T hT μ v hv hcart hpos n).1)
      (fun n z hz ↦ (C.fixedExteriorTensor_grading_bound T hT μ v hv hcart hpos n).2 z (by dsimp only [t] at *; linarith))
    intro a ha x hx
    let v := Q.normalizedCoinductionCounit Z x
    let j := compactLieInducedGenerator Q.oppositeParabolic
      ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
    let y : U.asGK.V := ⟨j v, Q.normalizedOppositeGenerator_mem_compactSubmodule hC Z v⟩
    exact ⟨y, hlow a ha x hx⟩
  haveI := C.rightDerived_compactHom_map_isIso_of_relativeChainMap D₀ hD hDfin S hS hSfin
    i₀ h₀ j₀ hj₀ ε T i hchain
  change IsIso (F.map ((RK).map i ≫
    (Q.rightCohomologicalInduction_compactLieIso hC hB Q.degree Z).inv))
  simp only [Functor.map_comp]
  infer_instance

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 4500 in
/-- The right bottom-layer map identifies the multiplicity spaces of the
corresponding highest weights. The calculation uses only the lowest
grading of the normalized parabolic comparison. -/
theorem rightBottomLayer_compactHom_map_isIso_of_grading
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ Wq) Wq) ≃ₗ[ℂ] ℂ)
    (Z : Representations.{u} Q.leviPair)
    (ξ : C.Weight)
    (hscalar : ∀ x, (Q.normalizedLevi Z).action Q.gradingInLevi x =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • x)
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    IsIso (((linearCoyoneda ℂ _).obj (Opposite.op T)).map
      (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)) := by
  refine C.rightBottomLayer_compactHom_map_isIso_of_grading_le D₀ hD hDfin S hS hSfin
    i₀ h₀ j₀ hj₀ ε Z _ hscalar (ξ + C.noncompactShift) ?_ T hT v hv hcart hpos
  rw [C.determinantTrace_eq_compactRadicalTrace_add_noncompactShift]
  simp only [LinearMap.add_apply, Complex.add_re]
  linarith

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 4500 in
/-- The right bottom-layer map identifies the multiplicity spaces of the
corresponding highest weights. The calculation uses only the lowest
grading of the normalized parabolic comparison. -/
theorem rightBottomLayer_compactHom_map_isIso
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ Wq) Wq) ≃ₗ[ℂ] ℂ)
    (Z : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    IsIso (((linearCoyoneda ℂ _).obj (Opposite.op T)).map
      (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)) :=
  C.rightBottomLayer_compactHom_map_isIso_of_grading D₀ hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ ε
    Z ξ (C.normalizedLevi_grading_of_occurring_highestWeight Z param hχ τ ξ hξ hocc)
    T hT v hv hcart hpos


set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4500 in
/-- A compact type with grading below the determinant-shifted inducing
grading has zero multiplicity in normalized right cohomological induction. -/
theorem rightCohomologicalInduction_compactHom_eq_zero_of_grading_lt
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ Wq) Wq) ≃ₗ[ℂ] ℂ)
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hscalar : ∀ x, (Q.normalizedLevi Z).action Q.gradingInLevi x = s • x)
    (μ : C.Weight)
    (hs : (μ C.compactGrading).re +
      (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re < s.re)
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction Q.degree Z)) :
    f = 0 := by
  let Y : Representations.{u} MPair := 0
  let V := (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)
  let i : Y ⟶ V := 0
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  letI : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let Td := finiteDualModule hB (restrictCompact r T)
  let t := C.tangent C.compactGrading
  let a := (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re
  have hlt : a < s.re := hs
  obtain ⟨hY, hzero, _⟩ := Q.normalizedCoinduced_lowest_grading Z t
    C.ambient_inclusion_tangent_compactGrading s hscalar
  have hV : V.coaction = (Q.normalizedCoinduced.{u, u, u} Z).coaction :=
    inflate_coaction P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC) (Q.normalizedCoinduced.{u, u, u} Z)
  rw [← hV] at hY hzero
  have hY₀ : IsZero Y := Limits.isZero_zero _
  have h₀Y (x : Y.V) : x = 0 := by
    have hz := LinearMap.congr_fun
      (congrArg (linearMap (X := Y) (Y := Y)) ((Limits.IsZero.iff_id_eq_zero Y).mp hY₀)) x
    simpa only [linearMap_id, LinearMap.id_apply, linearMap_zero, LinearMap.zero_apply] using hz
  have hchain : IsIso (compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) (hM) (hi) hB
      ((tensorRight Td hB).map i)) := by
    refine compactPairRelativeTensorChainMap_isIso_of_weight_bound (H) (MPair) (HPair)
      (hM) (hi) hB (hinc) (hder) (hH) S hS j₀ hj₀ t i Td
      (fun x y _ ↦ (h₀Y x).trans (h₀Y y).symm) a hY ?_
      (fun n ↦ (C.fixedExteriorTensor_grading_bound T hT μ v hv hcart hpos n).1)
      (fun n ↦ (C.fixedExteriorTensor_grading_bound T hT μ v hv hcart hpos n).2)
    intro z hz
    letI : TauCeti.Comodule ℂ B V.V := V.coaction
    let A : Module.End ℂ V.V := coactComponent (tangentFunctional B t)
    have hz₀ : A.eigenspace z = ⊥ := hzero z (hz.trans_lt hlt)
    change A.eigenspace z ≤ (linearMap i).range
    exact hz₀.le.trans bot_le
  haveI := C.rightDerived_compactHom_map_isIso_of_relativeChainMap D₀ hD hDfin S hS hSfin
    i₀ h₀ j₀ hj₀ ε T i hchain
  let e := Q.rightCohomologicalInduction_compactLieIso hC hB Q.degree Z
  haveI : EnoughInjectives (Representations.{u} MPair) := enoughInjectives (hM)
  letI : (zuckermanFunctor (Q := MPair) (hK) Q.restriction.toCoalgHom.toLinearMap).Additive :=
    (restrictCompactZuckermanAdjunction (Q.compactLiePairRestriction hC) (hK)).right_adjoint_additive
  have hR₀ : IsZero ((RK).obj Y) := by
    let Γ := zuckermanFunctor (Q := MPair) (hK) Q.restriction.toCoalgHom.toLinearMap
    letI : Γ.Additive := inferInstanceAs
      (zuckermanFunctor (Q := MPair) (hK) Q.restriction.toCoalgHom.toLinearMap).Additive
    letI : Injective Y := hY₀.injective
    let I := InjectiveResolution.self Y
    have hterm (n : ℕ) : IsZero (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X n) := by
      apply Γ.map_isZero
      change IsZero (((CochainComplex.single₀ (Representations.{u} MPair)).obj Y).X n)
      by_cases hn : n = 0
      · subst n
        exact hY₀.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Y).symm
      · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 Y n (by omega)
    exact ((HomologicalComplex.ExactAt.of_isZero (hterm Q.degree)).isZero_homology).of_iso
      (I.isoRightDerivedObj Γ Q.degree)
  have he : IsZero (F.obj ((RK).obj V)) :=
    (F.map_isZero hR₀).of_iso (asIso (F.map ((RK).map i))).symm
  have hF : IsZero (F.obj ((ResK).obj (Q.rightCohomologicalInduction Q.degree Z))) :=
    he.of_iso (F.mapIso e)
  exact @Subsingleton.elim (F.obj ((ResK).obj (Q.rightCohomologicalInduction Q.degree Z)))
    (ModuleCat.subsingleton_of_isZero hF) f 0

end ClassicalFPP.BottomLayerCartan
