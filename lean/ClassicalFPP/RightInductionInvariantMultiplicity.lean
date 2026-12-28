import ClassicalFPP.RightBottomLayerInvariantAction
import ClassicalFPP.CompactBottomLayerLeviNaturality
import ClassicalFPP.RightInductionInducingMultiplicity

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)

local notation "V" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "N" => Q.compactOppositeNilradical
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z

private theorem postcompose_map_conjugate {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} {W : D} (e : X ≅ Y)
    {f : X ⟶ X} {b : F.obj Y ⟶ W} {p : W ⟶ W}
    (h : F.map f ≫ F.map e.hom ≫ b = F.map e.hom ≫ b ≫ p) :
    F.map (e.inv ≫ f ≫ e.hom) ≫ b = b ≫ p := by
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, h,
    ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.id_comp]

/-- Trivializing the determinant line commutes with postcomposition on
the original Levi coefficient. -/
theorem compactBottomLayerCoefficientUntwist_postcompose
    (φ : (⋀[ℂ]^Q.degree (N)) ≃ₗ[ℂ] ℂ) (p : V ⟶ V) (v : U) :
    letI := cU
    Q.compactBottomLayerCoefficientUntwist hC hB Z φ
      (Q.compactBottomLayerDeterminantEnd hC hB Z p v) =
      linearMap p (Q.compactBottomLayerCoefficientUntwist hC hB Z φ v) := by
  letI := cU
  let e := Q.compactBottomLayerCoefficientUntwist hC hB Z φ
  let f := Q.compactBottomLayerDeterminantEnd hC hB Z p
  have h : e.toLinearMap.comp f.toLinearMap = (linearMap p).comp e.toLinearMap := by
    apply TensorProduct.ext'
    intro l z
    change e (l ⊗ₜ[ℂ] linearMap p z) = linearMap p (e (l ⊗ₜ[ℂ] z))
    let q := Q.compactBottomLayerDeterminantLineEquiv hC hB
    exact (map_smul (linearMap p) (φ (q.symm (q l))) z).symm
  exact LinearMap.congr_fun h v

local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket
local notation "d" => Q.degree
local notation "RΓ" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap
local notation "bot" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB

/-- The square for the actual right bottom layer, expressed directly on
its original compactly generated coefficient. -/
theorem rightBottomLayerSourceEnd_fixedEnveloping
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1) (a : K)
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : ℂ ⊗[ℝ] g₀))
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v) :
    (RΓ d).map (Q.compactBottomLayerSourceEnd hC hB Z
        (Q.compactOppositeCoefficient_projectedEnd hC hB hc Z a)) ≫ bot =
      bot ≫ (ambientFixedEnvelopingEnd hC a).app (Q.rightCohomologicalInduction d Z) := by
  let e := Q.compactBottomLayerSourceIso hC hB Z
  have h := Q.rightBottomLayer_fixedEnveloping hC hB hc Z a t ht s hs e
    (Classical.choose_spec (Q.exists_compactOppositeInducedPair_iso hC Z hB))
  exact postcompose_map_conjugate (RΓ d) e h

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.BottomLayerCartan

open ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket

set_option maxRecDepth 3200 in
set_option maxHeartbeats 650000 in
/-- For matching highest weights the right-induction multiplicity
isomorphism intertwines all compact-invariant enveloping operators
with their determinant-translated relative projections. -/
theorem exists_rightCohomologicalInduction_inducingMultiplicityEquiv_fixedEnveloping_of_grading
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
    (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (Z : Representations.{u} Q.leviPair)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ)
    (hscalar : ∀ x, (Q.normalizedLevi Z).action Q.gradingInLevi x =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • x)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    letI := τ.action
    letI := Z.coaction
    let I := Q.rightCohomologicalInduction Q.degree Z
    ∃ E : (T ⟶ (R).obj I) ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) Z.V,
      ∀ (a : K) (f : T ⟶ (R).obj I) (w : Fin τ.dim → ℂ),
        E (f ≫ (ambientFixedEnvelopingEnd hC a).app I) w =
          UniversalEnvelopingAlgebra.lift ℂ Z.action
            (Q.cohomologicalFixedEnvelopingProjection hC hB hc a).val (E f w) := by
  letI := PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
  letI := PairHecke.enoughProjectives S hS hSfin (Q.compactOppositeParabolicPair_preservesBracket hC hB)
  let N := Q.compactOppositeNilradical
  have hdim : Module.finrank ℂ (⋀[ℂ]^Q.degree N) = Module.finrank ℂ ℂ := by
    rw [exteriorPower.finrank_eq, Q.finrank_compactOppositeNilradical hC hB,
      Nat.choose_self, Module.finrank_self]
  let φ := LinearEquiv.ofFinrankEq (⋀[ℂ]^Q.degree N) ℂ hdim
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  let W := (Q.oppositeInducedCompactSubmodule hC Z).asGK
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let b := Q.rightCohomologicalInductionBottomLayerMap hC Z hB
  let I := Q.rightCohomologicalInduction Q.degree Z
  have hb : IsIso (F.map b) :=
    C.rightBottomLayer_compactHom_map_isIso_of_grading D₀ hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ ε
      Z ξ hscalar T hT v hv hcart hpos
  have hcomparison := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
    D₀ hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ ε
  obtain ⟨Dcomp, _⟩ := hcomparison
  let β := F.mapIso (Dcomp.app W) ≪≫ asIso (F.map b)
  let OT := Q.compactOppositeTypeCoefficient hC hB T
  let U := Q.CompactOppositeDeterminantLeviSpace hC hB Z
  let V := Q.CompactOppositeNilradicalCoinvariants hC hB OT
  let cU := Q.compactOppositeDeterminantLeviCoaction hC hB Z
  let cV := Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
  let χ := Q.noncompactDeterminantCharacter hC hB
  let σ := characterTwistLeviType χ τ
  letI : AddCommGroup U := TensorProduct.addCommGroup
  letI : AddCommGroup V := Submodule.Quotient.addCommGroup _
  letI := cU
  letI := cV
  letI := Z.coaction
  letI := τ.action
  letI := σ.action
  letI := twist («V» := Z.V) χ
  let l := CompactHecke.localUnit S hS (Singleton.singleton j₀)
  let hl := CompactHecke.integralAtTrivial_left S hS j₀ hj₀
  let h₁ := CompactHecke.integralAtTrivial_one S hS j₀ hj₀
  let α := Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z S hS j₀ hj₀
    D₀ hD hDfin hSfin i₀ h₀ l hl h₁
  have hdeterminant := C.compactPair_nilradical_equiv_determinantTwist T hT
    (ξ + C.noncompactShift) v hv hcart hpos τ ξ hτ rfl
  obtain ⟨e, he⟩ := hdeterminant
  let γ : Hom ℂ B V U ≃ₗ[ℂ] Hom ℂ B (Fin σ.dim → ℂ) Z.V :=
    linearEquivComoduleHomCongr e (Q.compactBottomLayerCoefficientUntwist hC hB Z φ) he
      (Q.compactBottomLayerCoefficientUntwist_colinear hC hB Z φ)
  let δ := (characterTwistHomEquiv χ τ.action Z.coaction).symm
  let E := β.symm.toLinearEquiv.trans (α.toLinearEquiv.trans (γ.trans δ))
  refine ⟨E, ?_⟩
  intro a f w
  let p := Q.compactOppositeCoefficient_projectedEnd hC hB hc Z a
  let u := Q.compactBottomLayerSourceEnd hC hB Z p
  let aI := (ambientFixedEnvelopingEnd hC a).app I
  let BK := PairHecke.bernsteinDerived D₀ hD hDfin S hS hSfin
    (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
    (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
  let t := C.tangent C.compactGrading
  let s := ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi
  have hs := hscalar
  have ht := C.ambient_inclusion_tangent_compactGrading
  have hbot := Q.rightBottomLayerSourceEnd_fixedEnveloping hC hB Z hc a t ht s hs
  have hβ : ∀ g, β.hom (g ≫ BK.map u) = β.hom g ≫ aI := by
    intro g
    change (g ≫ BK.map u) ≫ Dcomp.hom.app W ≫ b = (g ≫ Dcomp.hom.app W ≫ b) ≫ aI
    simp only [Category.assoc]
    rw [reassoc_of% (Dcomp.hom.naturality u), hbot]
  have hβ' : β.inv (f ≫ aI) = β.inv f ≫ BK.map u := by
    apply β.toLinearEquiv.injective
    change β.hom (β.inv (f ≫ aI)) = β.hom (β.inv f ≫ BK.map u)
    exact (β.toLinearEquiv.apply_symm_apply (f ≫ aI)).trans
      (((hβ (β.inv f)).trans
        (congrArg (· ≫ aI) (β.toLinearEquiv.apply_symm_apply f))).symm)
  have hα := Q.compactBottomLayer_compactHomIsoLeviHom_postcompose hC hB Z T
    S hS j₀ hj₀ D₀ hD hDfin hSfin i₀ h₀ l hl h₁ p (β.inv f)
  have hα' := (congrArg (fun z ↦ α.hom z) hβ').trans hα
  let L := γ.trans δ
  exact (congrArg (fun z : Hom ℂ B V U ↦ L z w) hα').trans
    (Q.compactBottomLayerCoefficientUntwist_postcompose hC hB Z φ p
      (α.hom (β.inv f) (e.symm w)))

/-- For matching highest weights the right-induction multiplicity
isomorphism intertwines all compact-invariant enveloping operators
with their determinant-translated relative projections. -/
theorem exists_rightCohomologicalInduction_inducingMultiplicityEquiv_fixedEnveloping
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
    (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (Z : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    letI := τ.action
    letI := Z.coaction
    let I := Q.rightCohomologicalInduction Q.degree Z
    ∃ E : (T ⟶ (R).obj I) ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) Z.V,
      ∀ (a : K) (f : T ⟶ (R).obj I) (w : Fin τ.dim → ℂ),
        E (f ≫ (ambientFixedEnvelopingEnd hC a).app I) w =
          UniversalEnvelopingAlgebra.lift ℂ Z.action
            (Q.cohomologicalFixedEnvelopingProjection hC hB hc a).val (E f w) :=
  C.exists_rightCohomologicalInduction_inducingMultiplicityEquiv_fixedEnveloping_of_grading
    hc D₀ hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ Z τ ξ hτ
    (C.normalizedLevi_grading_of_occurring_highestWeight Z param hχ τ ξ hτ hocc) T hT v hv hcart hpos

end ClassicalFPP.BottomLayerCartan
