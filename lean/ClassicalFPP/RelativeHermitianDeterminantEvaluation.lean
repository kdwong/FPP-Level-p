import ClassicalFPP.RelativeHermitianTensorCochains
import ClassicalFPP.RelativePairTensorEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.LieCochain

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativeTensorHermitianCochainIso relativePairTensorCochainIso

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  (γ : PairConjugation P) (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (X : Representations.{u} P)

local notation "DX" => restrictedHermitianDual X γ hB hP
local notation "Y" => Functor.obj (tensorRight (finiteDualModule hB T) hB) (DX)
local notation "L" => relativePairCochainComplex H P Q hP hi hB hinc hder (Y) hQ
local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder
local notation "κ" => relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T (DX)
local notation "τ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ T X

/-- On every exterior generator, the actual Hermitian transpose of the
tensor--Hom representative is conjugate evaluation on the conjugate exterior
arguments, with no finite-dimensionality assumption on the inducing module. -/
theorem relativeHermitianTranspose_tensor_inv_eval (n : ℕ)
    (a : (L).X n) (v : Fin n → g) (x : X.V) (t : T.V) :
    restrictedHermitianEvaluation T γ hB hP
      (linearMap ((τ).hom.f n ((κ).inv.f n a))
        (compactLieInducedGenerator H (Z n).action
          (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x)) t =
      conj (restrictedHermitianEvaluation X γ hB hP
        (tensorDualEval hB T (DX) (a.val (fun i ↦ γ.lie (v i))) t) x) := by
  have h := relativeTensorHermitianCochainIso_evaluation
    H P Q hP hi hB hinc hder hQ γ T X n ((κ).inv.f n a) v x t
  have he := relativePairTensorCochainIso_inv_eval
    H P Q hP hi hB hinc hder hQ hred T (DX) n a (fun i ↦ γ.lie (v i)) t
  exact h.trans (congrArg (fun z ↦ conj (restrictedHermitianEvaluation X γ hB hP z x)) he)

variable {ι : Type u} [DecidableEq ι]
  (htrace : ∀ x : H, LinearMap.trace ℂ (g ⧸ H.toSubmodule) (quotientAdjointLieHom H x) = 0)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "c" => quotientAdjointComodule H P Q hi hB
local notation "m" => Module.finrank ℂ (g ⧸ H.toSubmodule)
local notation "Yt" => tensorProduct
  (compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace) (Y) hB

/-- The prescribed relative Hermitian transpose of an actual determinant
representative evaluates by normalized determinant contraction, after the
actual quotient and averaging maps. -/
theorem relativeHermitianTranspose_duality_projection_eval {j k : ℕ} (h : j + k = m)
    (z : Chains g (Yt).V j) (v : Fin k → g) (x : X.V) (t : T.V) :
    letI := rationalChainComodule (c) (determinantCoefficientComodule (c) (Y).coaction hB m) j
    restrictedHermitianEvaluation T γ hB hP
      (linearMap ((τ).hom.f k ((κ).inv.f k
        (compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ (Y) htrace D hD i₀ h₀ h
          (compactPairRelativeChainProjection H P Q hP hi hB (Yt) j z))))
        (compactLieInducedGenerator H (Z k).action
          (exteriorPower.ιMulti ℂ k (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x)) t =
      conj (restrictedHermitianEvaluation X γ hB hP
        (tensorDualEval hB T (DX)
          (determinantChainContraction m j k
            (CompactHecke.averageAtTrivial D hD i₀ (quotientChainMap H.toSubmodule j z))
            (H.toSubmodule.mkQ ∘ (fun i ↦ γ.lie (v i)))) t) x) := by
  letI := rationalChainComodule (c) (determinantCoefficientComodule (c) (Y).coaction hB m) j
  have he := relativeHermitianTranspose_tensor_inv_eval H P Q hP hi hB hinc hder hQ hred γ T X k
    (compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ (Y) htrace D hD i₀ h₀ h
      (compactPairRelativeChainProjection H P Q hP hi hB (Yt) j z)) v x t
  have hp := compactRelativeDualityTerm_projection
    H P Q hP hi hB hinc hder hQ (Y) htrace D hD i₀ h₀ h z (fun i ↦ γ.lie (v i))
  exact he.trans (congrArg (fun w ↦ conj (restrictedHermitianEvaluation X γ hB hP
    (tensorDualEval hB T (DX) w t) x)) hp)

end ClassicalFPP.LieCochain
