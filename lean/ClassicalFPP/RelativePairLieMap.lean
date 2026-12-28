import ClassicalFPP.RelativeEnvelopingLieMap
import ClassicalFPP.CompactRelativeChainMap
import ClassicalFPP.RelativeAugmentationEvaluation
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.LieRestrictionTensor

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

set_option allowUnsafeReducibility true in
attribute [local reducible] RationalInduction.pairModule relativeExteriorGKModule
  Representations.restrictLieFunctor Representations.inflate relativePairTrivial

local instance pairLieMapChainsAddGroup {W V : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    AddCommGroup (Chains W V n) := TensorProduct.addCommGroup

universe u

variable {B g g' : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieRing g'] [LieAlgebra ℂ g'] [FiniteDimensional ℂ g']
  (P : GKCoordinates B g) [P.Presentation] (P' : GKCoordinates B g') [P'.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
  (H : LieSubalgebra ℂ g) (L : GKCoordinates B H) [L.Presentation]
  (hi : (H.incl.toLinearMap.rTensor B).comp L.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp L.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (H' : LieSubalgebra ℂ g') (L' : GKCoordinates B H') [L'.Presentation]
  (hi' : (H'.incl.toLinearMap.rTensor B).comp L'.adjoint.coact = P'.adjoint.coact.comp H'.incl.toLinearMap)
  (hinc' : H'.incl.comp L'.inclusion = P'.inclusion)
  (hder' : letI := P'.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g'),
      coactComponent (tangentFunctional B d) x = ⁅P'.inclusion d, x⁆)
  (hB : AlgebraicPointsSeparate B) (j : g →ₗ⁅ℂ⁆ g')
  (hjinc : j.comp P.inclusion = P'.inclusion)
  (hjco : (j.toLinearMap.rTensor B).comp P.adjoint.coact = P'.adjoint.coact.comp j.toLinearMap)
  (hjH : H.toSubmodule ≤ H'.toSubmodule.comap j.toLinearMap)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "U'" => UniversalEnvelopingAlgebra ℂ g'
local notation "CU" => EnvelopingCoaction.comodule P.adjoint hP
local notation "CU'" => EnvelopingCoaction.comodule P'.adjoint hP'
local notation "Uj" => TauCeti.UniversalEnvelopingAlgebra.map ℂ j
local notation "cR" => relativeEnvelopingChainCoaction H P L hP hi hB
local notation "cR'" => relativeEnvelopingChainCoaction H' P' L' hP' hi' hB
local notation "E" => relativeEnvelopingInducedEquiv H
local notation "E'" => relativeEnvelopingInducedEquiv H'
local notation "X" => relativeInducedPair H P L hP hi hB hinc hder
local notation "X'" => relativeInducedPair H' P' L' hP' hi' hB hinc' hder'
local notation "F" => relativeInducedLieMap j H H' hjH
local notation "Res" => restrictLieFunctor j hjinc hjco
local notation "K" => relativePairComplex H P L hP hi hB hinc hder
local notation "K'" => relativePairComplex H' P' L' hP' hi' hB hinc' hder'

local instance pairLieRestrictionAdditive : (Res).Additive where
  map_add := by
    intro A B a₀ a₁
    exact hom_ext rfl

include hjco in
/-- The canonical relative enveloping map is colinear for the actual
rational pair coactions. -/
theorem relativeInducedLieMap_colinear (n : ℕ) :
    ((F n).rTensor B).comp (X n).coact = (X' n).coact.comp (F n) := by
  letI := P.adjoint; letI := P'.adjoint
  letI := CU; letI := CU'
  let a : Hom ℂ B g g' := ⟨j.toLinearMap, hjco⟩
  let b : Hom ℂ B (U) (U') :=
    ⟨(Uj).toLinearMap, EnvelopingCoaction.natural P.adjoint hP P'.adjoint hP' j hjco⟩
  letI := cR n; letI := cR' n
  let r := rationalRelativeChainHom P.adjoint P'.adjoint (CU) (CU') hB a b
    envelopingChainAction (LieAlgebra.ad ℂ g).toLinearMap
    envelopingChainAction (LieAlgebra.ad ℂ g').toLinearMap H.toSubmodule H'.toSubmodule
    (relativeEnvelopingChainBracket_atPoint P hP) (relativeEnvelopingChainAction_atPoint P hP)
    (relativeEnvelopingChainBracket_atPoint P' hP') (relativeEnvelopingChainAction_atPoint P' hP')
    (atPoint_subpair_stable H P L hi) (atPoint_subpair_stable H' P' L' hi')
    j.map_lie (by
      intro x u
      change (Uj) (envelopingChainAction x u) = envelopingChainAction (j x) ((Uj) u)
      simp only [envelopingChainAction_apply, map_neg, map_mul,
        TauCeti.UniversalEnvelopingAlgebra.map_ι]) hjH n
  have hr : (relativeEnvelopingLieMap j H H' hjH n).rTensor B ∘ₗ (cR n).coact =
      (cR' n).coact ∘ₗ relativeEnvelopingLieMap j H H' hjH n := r.map_coact
  apply colinear_of_algebraicPoints hB
  intro p v
  obtain ⟨z, rfl⟩ := (E n).surjective v
  have es := relativeEnvelopingInducedEquiv_colinear H P L hP hi hB hinc hder n
  have et := relativeEnvelopingInducedEquiv_colinear H' P' L' hP' hi' hB hinc' hder' n
  erw [← relativeInducedPair_coaction H P L hP hi hB hinc hder n] at es
  erw [← relativeInducedPair_coaction H' P' L' hP' hi' hB hinc' hder' n] at et
  have hs := atPoint_natural p (E n).toLinearMap es z
  have ht := atPoint_natural p (E' n).toLinearMap et (relativeEnvelopingLieMap j H H' hjH n z)
  have hraw := atPoint_natural p (relativeEnvelopingLieMap j H H' hjH n) hr z
  change F n (atPoint p (X n).coaction (E n z)) =
    atPoint p (X' n).coaction (F n (E n z))
  have heval (w : RelativeChains envelopingChainAction (LieAlgebra.ad ℂ g).toLinearMap H.toSubmodule n) :
      F n (E n w) = E' n (relativeEnvelopingLieMap j H H' hjH n w) := by
    simp only [relativeInducedLieMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  calc
    _ = F n (E n (atPoint p (cR n) z)) := congrArg (F n) hs
    _ = E' n (relativeEnvelopingLieMap j H H' hjH n (atPoint p (cR n) z)) := heval _
    _ = E' n (atPoint p (cR' n) (relativeEnvelopingLieMap j H H' hjH n z)) :=
      congrArg (E' n) hraw.symm
    _ = atPoint p (X' n).coaction (E' n (relativeEnvelopingLieMap j H H' hjH n z)) := ht.symm
    _ = _ := congrArg (atPoint p (X' n).coaction) (heval z).symm

/-- The canonical map on standard terms is a morphism of algebraic pairs. -/
def relativePairLieMap (n : ℕ) : X n ⟶ (Res).obj (X' n) :=
  ofMap (F n) (by
    refine ⟨?_, ?_⟩
    · intro x v
      have h := relativeInducedLieMap_smul j H H' hjH n (UniversalEnvelopingAlgebra.ι ℂ x) v
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι] at h
      exact h
    · rw [restrictLieFunctor_coact]
      exact (relativeInducedLieMap_colinear P P' hP hP' H L hi hinc hder
          H' L' hi' hinc' hder' hB j hjco hjH n).symm)

local notation "φ" => relativePairLieMap P P' hP hP' H L hi hinc hder
  H' L' hi' hinc' hder' hB j hjinc hjco hjH

/-- The canonical exterior map is a morphism of the actual standard
relative complexes in the algebraic pair category. -/
def relativePairLieComplexMap : (K) ⟶ ((Res).mapHomologicalComplex (ComplexShape.down ℕ)).obj (K') where
  f n := φ n
  comm' i k hik := by
    obtain rfl : k + 1 = i := hik
    have hd : (K).d (k + 1) k = relativePairBoundary H P L hP hi hB hinc hder k :=
      ChainComplex.of_d (X) (relativePairBoundary H P L hP hi hB hinc hder) k
    have hd' : (K').d (k + 1) k = relativePairBoundary H' P' L' hP' hi' hB hinc' hder' k :=
      ChainComplex.of_d (X') (relativePairBoundary H' P' L' hP' hi' hB hinc' hder') k
    change φ (k + 1) ≫ (Res).map ((K').d (k + 1) k) = (K).d (k + 1) k ≫ φ k
    rw [hd, hd']
    apply hom_ext
    have hs := relativeInducedLieMap_boundary j H H' hjH k
    change ((relativeInductionBoundary H' k).restrictScalars ℂ).comp (F (k + 1)) =
      (F k).comp ((relativeInductionBoundary H k).restrictScalars ℂ)
    exact hs.symm

/-- The actual pair morphism retains the prescribed exterior-generator formula. -/
theorem relativePairLieMap_generator (n : ℕ) (w : ⋀[ℂ]^n g) :
    linearMap (φ n) (compactLieInducedGenerator H (relativeExteriorAction H n)
      (exteriorPower.map n H.toSubmodule.mkQ w)) =
    compactLieInducedGenerator H' (relativeExteriorAction H' n)
      (exteriorPower.map n H'.toSubmodule.mkQ (exteriorPower.map n j.toLinearMap w)) := by
  change F n (compactLieInducedGenerator H (relativeExteriorAction H n)
    (exteriorPower.map n H.toSubmodule.mkQ w)) = _
  have h := relativeInducedLieMap_projection j H H' hjH n w (1 : U)
  simp only [map_one] at h
  convert h using 1 <;> rfl

/-- The canonical pair morphism preserves the actual trivial-coefficient
augmentation, under the common scalar identification. -/
theorem relativePairLieMap_augmentation (v : (X 0).V) :
    (linearMap (relativePairAugmentation H' P' L' hP' hi' hB hinc' hder')
      (linearMap (φ 0) v)).down =
      (linearMap (relativePairAugmentation H P L hP hi hB hinc hder) v).down := by
  change relativeInductionAugmentation H' (F 0 v) = relativeInductionAugmentation H v
  exact LinearMap.congr_fun (relativeInducedLieMap_augmentation j H H' hjH) v

section Coefficients

variable (Z : Representations.{u} P) (Y : Representations.{u} P') (a : Z ⟶ (restrictLieFunctor j hjinc hjco).obj Y)

local notation "σ" => ComplexShape.down ℕ
local notation "Φ" => relativePairLieComplexMap P P' hP hP' H L hi hinc hder
  H' L' hi' hinc' hder' hB j hjinc hjco hjH


/-- The actual exterior comparison tensored with a prescribed coefficient
morphism, using the established restriction--tensor isomorphism. -/
def relativePairLieCoefficientComplexMap :
    ((tensorRight Z hB).mapHomologicalComplex (σ)).obj (K) ⟶
      ((Res).mapHomologicalComplex (σ)).obj (((tensorRight Y hB).mapHomologicalComplex (σ)).obj (K')) := by
  exact (NatTrans.mapHomologicalComplex (tensorRightFactorNatTrans hB a) (σ)).app (K) ≫
    ((tensorRight ((Res).obj Y) hB).mapHomologicalComplex (σ)).map (Φ) ≫
      ((Functor.mapHomologicalComplexCompIso
        (Iso.symm (restrictLieTensorIso j hjinc hjco hB Y)) (σ)).app (K')).hom

local notation "Ψ" => relativePairLieCoefficientComplexMap P P' hP hP' H L hi hinc hder
  H' L' hi' hinc' hder' hB j hjinc hjco hjH Z Y a

/-- The coefficient complex comparison is the original exterior map
tensored with the prescribed coefficient map on every pure tensor. -/
theorem relativePairLieCoefficientComplexMap_tmul (n : ℕ) (k : ((K).X n).V) (z : Z.V) :
    linearMap ((Ψ).f n) (k ⊗ₜ[ℂ] z) = linearMap (φ n) k ⊗ₜ[ℂ] linearMap a z := by
  let e := (restrictLieTensorIso j hjinc hjco hB Y).app ((K').X n)
  have he (v : ((K').X n).V ⊗[ℂ] Y.V) : linearMap e.inv v = v := by
    have hv := LinearMap.congr_fun (congrArg (fun f ↦ linearMap f) e.hom_inv_id) v
    change linearMap e.inv v = v at hv
    exact hv
  change linearMap e.inv (linearMap (φ n) k ⊗ₜ[ℂ] linearMap a z) = _
  exact he _

variable (hL : Function.Surjective L.inclusion) (hL' : Function.Surjective L'.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "JZ" => relativePairProjectiveResolutionArbitrary H P L hP hi hB hinc hder hL Z l hl h₁
local notation "JY" => relativePairProjectiveResolutionArbitrary H' P' L' hP' hi' hB hinc' hder' hL' Y l hl h₁

/-- The coefficient comparison is augmented over the actual coefficient
morphism, for the established arbitrary-coefficient projective resolutions. -/
theorem relativePairLieCoefficientComplexMap_augmentation :
    (Ψ).f 0 ≫ (Res).map ((JY).π.f 0) = (JZ).π.f 0 ≫ a := by
  apply hom_ext
  apply TensorProduct.ext'
  intro k z
  change linearMap ((JY).π.f 0) (linearMap ((Ψ).f 0) (k ⊗ₜ[ℂ] z)) =
    linearMap a (linearMap ((JZ).π.f 0) (k ⊗ₜ[ℂ] z))
  rw [relativePairLieCoefficientComplexMap_tmul,
    relativePairProjectiveResolutionArbitrary_π_tmul H' P' L' hP' hi' hB hinc' hder' hL' l hl h₁ Y,
    relativePairProjectiveResolutionArbitrary_π_tmul H P L hP hi hB hinc hder hL l hl h₁ Z,
    map_smul]
  exact congrArg (fun c : ℂ ↦ c • linearMap a z)
    (relativePairLieMap_augmentation P P' hP hP' H L hi hinc hder
      H' L' hi' hinc' hder' hB j hjinc hjco hjH k)

end Coefficients

end ClassicalFPP.LieCochain
