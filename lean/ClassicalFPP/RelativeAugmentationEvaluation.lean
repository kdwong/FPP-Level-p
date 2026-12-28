import ClassicalFPP.RelativePairCoefficients
import ClassicalFPP.RelativeComplexConjugation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.Representations Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder
local notation "I" => relativeInducedPair H P Q hP hi hB hinc hder
local notation "q" => H.toSubmodule.mkQ

local instance augmentationChainsAddGroup (n : ℕ) :
    AddCommGroup (Chains g (UniversalEnvelopingAlgebra ℂ g) n) := TensorProduct.addCommGroup

/-- A pair morphism from a standard relative tensor term is determined on its
exterior inducing generators, with no finiteness condition on the coefficient. -/
theorem relativePairTensor_hom_ext (X Y : Representations.{u} P) (n : ℕ)
    {f f' : tensorProduct (I n) X hB ⟶ Y}
    (h : ∀ (v : Fin n → g) (x : X.V),
      linearMap f (compactLieInducedGenerator H (Z n).action
          (exteriorPower.ιMulti ℂ n (fun i ↦ q (v i))) ⊗ₜ[ℂ] x) =
        linearMap f' (compactLieInducedGenerator H (Z n).action
          (exteriorPower.ιMulti ℂ n (fun i ↦ q (v i))) ⊗ₜ[ℂ] x)) : f = f' := by
  let A := tensorProduct (Z n) ((restrictLieFunctor H.incl hinc hi).obj X) hB
  let e := RationalInduction.pairInducedTensorIso H P Q hP hi hinc hder hB (Z n) X
  apply (cancel_epi e.hom).mp
  apply RationalInduction.pairInduced_hom_ext H P Q A hP hi hinc hder Y
  intro w
  let j := compactLieInducedGenerator H A.action
  have he : (linearMap (e.hom ≫ f)).comp j = (linearMap (e.hom ≫ f')).comp j := by
    apply TensorProduct.ext'
    intro z x
    have hgen := RationalInduction.pairInducedTensorHom_generator H P Q hP hi hinc hder hB (Z n) X z x
    have hz : linearMap f (compactLieInducedGenerator H (Z n).action z ⊗ₜ[ℂ] x) =
        linearMap f' (compactLieInducedGenerator H (Z n).action z ⊗ₜ[ℂ] x) := by
      let a := compactLieInducedGenerator H (Z n).action
      let m := (TensorProduct.mk ℂ (I n).V X.V).flip x
      have hz' : (linearMap f).comp (m.comp a) = (linearMap f').comp (m.comp a) := by
        apply exteriorPower.linearMap_ext
        apply AlternatingMap.ext
        intro v
        choose v' hv using fun i ↦ H.toSubmodule.mkQ_surjective (v i)
        have hv' : (fun i ↦ q (v' i)) = v := funext hv
        exact hv' ▸ h v' x
      exact LinearMap.congr_fun hz' z
    exact (congrArg (linearMap f) hgen).trans (hz.trans (congrArg (linearMap f') hgen).symm)
  exact LinearMap.congr_fun he w

/-- The standard relative augmentation sends the empty exterior generator to one. -/
theorem relativePairAugmentation_generator_zero (v : Fin 0 → g) :
    linearMap (relativePairAugmentation H P Q hP hi hB hinc hder)
      (compactLieInducedGenerator H (Z 0).action
        (exteriorPower.ιMulti ℂ 0 (fun i ↦ q (v i)))) = ULift.up (1 : ℂ) := by
  let U := UniversalEnvelopingAlgebra ℂ g
  let E := relativeEnvelopingInducedEquiv H 0
  let b : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
  let r := (relativeChainRelations envelopingChainAction b H.toSubmodule 0).mkQ
  let z := exteriorPower.ιMulti ℂ 0 v ⊗ₜ[ℂ] (1 : U)
  have he := relativeEnvelopingInducedEquiv_mkQ H 0 (exteriorPower.ιMulti ℂ 0 v) (1 : U)
  simp only [exteriorPower.map_apply_ιMulti] at he
  change ULift.up (relativeInductionAugmentation H _) = ULift.up (1 : ℂ)
  apply congrArg ULift.up
  have ha : relativeInductionAugmentation H (E (r z)) = 1 := by
    simp only [relativeInductionAugmentation, E, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (relativeEnvelopingAugmentation_mkQ H z).trans (by
      change envelopingAugmentation (envelopingZeroChainEquiv
        (exteriorPower.ιMulti ℂ 0 v ⊗ₜ[ℂ] (1 : U))) = 1
      rw [envelopingZeroChainEquiv_apply, map_one])
  exact (congrArg (relativeInductionAugmentation H) he).symm.trans ha

variable (hQ : Function.Surjective Q.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (X : Representations.{u} P)

local notation "R" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ X l hl h₁

/-- The actual augmentation of the arbitrary-coefficient resolution is scalar
evaluation of the trivial-factor augmentation on pure tensors. -/
theorem relativePairProjectiveResolutionArbitrary_π_tmul (k : ((K).X 0).V) (x : X.V) :
    linearMap ((R).π.f 0) (k ⊗ₜ[ℂ] x) =
      (linearMap (relativePairAugmentation H P Q hP hi hB hinc hder) k).down • x := by
  rfl

/-- Every coefficient vector is the augmentation of its empty exterior generator. -/
theorem relativePairProjectiveResolutionArbitrary_π_generator_zero (v : Fin 0 → g) (x : X.V) :
    linearMap ((R).π.f 0)
      (compactLieInducedGenerator H (Z 0).action
        (exteriorPower.ιMulti ℂ 0 (fun i ↦ q (v i))) ⊗ₜ[ℂ] x) = x := by
  rw [relativePairProjectiveResolutionArbitrary_π_tmul H P Q hP hi hB hinc hder hQ l hl h₁ X,
    relativePairAugmentation_generator_zero H P Q hP hi hB hinc hder v]
  exact one_smul ℂ x

end ClassicalFPP.LieCochain
