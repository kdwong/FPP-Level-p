import ClassicalFPP.RelativePairCoefficients
import ClassicalFPP.CompactRelativeDualityTerm

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.LieCochain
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
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (V : Representations.{u} P)

local notation "J" => relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T
local notation "Y" => Functor.obj (tensorRight (finiteDualModule hB T) hB) V
local notation "κ" => relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T V
local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder

set_option backward.isDefEq.respectTransparency false in
/-- On the standard relative generators, the actual cochain comparison is tensor evaluation. -/
theorem relativePairTensorCochainIso_hom_eval (n : ℕ)
    (f : (J).complex.X n ⟶ V) (v : Fin n → g) (t : T.V) :
    tensorDualEval hB T V (((κ).hom.f n f).val v) t =
      linearMap f (compactLieInducedGenerator H (Z n).action
        (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] t) := by
  change tensorDualEval hB T V
    ((relativePairCochainEquiv H P Q hP hi hB hinc hder (Y) hQ n
      (tensorDualHomLinearEquiv hB T
        ((relativePairComplex H P Q hP hi hB hinc hder).X n) V f)).val v) t = _
  rw [relativePairCochainEquiv_val, relativePairCochain_apply]
  exact tensorDualHomLinearEquiv_apply_eval hB T f _ t

set_option backward.isDefEq.respectTransparency false in
/-- The inverse cochain comparison evaluates a relative cochain on the same generators. -/
theorem relativePairTensorCochainIso_inv_eval (n : ℕ)
    (a : (relativePairCochainComplex H P Q hP hi hB hinc hder (Y) hQ).X n)
    (v : Fin n → g) (t : T.V) :
    linearMap ((κ).inv.f n a) (compactLieInducedGenerator H (Z n).action
        (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] t) =
      tensorDualEval hB T V (a.val v) t := by
  rw [← relativePairTensorCochainIso_hom_eval H P Q hP hi hB hinc hder hQ hred T V]
  have he : (κ).hom.f n ((κ).inv.f n a) = a := by
    exact congrArg (fun F ↦ F a) (HomologicalComplex.congr_hom (κ).inv_hom_id n)
  rw [he]

variable {ι : Type u} [DecidableEq ι]
  (htrace : ∀ x : H, LinearMap.trace ℂ (g ⧸ H.toSubmodule) (quotientAdjointLieHom H x) = 0)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "c" => quotientAdjointComodule H P Q hi hB
local notation "m" => Module.finrank ℂ (g ⧸ H.toSubmodule)
local notation "Yt" => tensorProduct
  (compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace) (Y) hB

set_option backward.isDefEq.respectTransparency false in
/-- Transposing the actual complementary duality term gives normalized determinant
contraction on relative generators, with the compact-type vector evaluated last. -/
theorem relativePairTensorCochainIso_inv_duality_projection {j k : ℕ} (h : j + k = m)
    (z : Chains g (Yt).V j) (v : Fin k → g) (t : T.V) :
    letI := rationalChainComodule (c) (determinantCoefficientComodule (c) (Y).coaction hB m) j
    linearMap ((κ).inv.f k
        (compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ (Y) htrace D hD i₀ h₀ h
          (compactPairRelativeChainProjection H P Q hP hi hB (Yt) j z)))
      (compactLieInducedGenerator H (Z k).action
        (exteriorPower.ιMulti ℂ k (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] t) =
      tensorDualEval hB T V
        (determinantChainContraction m j k
          (CompactHecke.averageAtTrivial D hD i₀ (quotientChainMap H.toSubmodule j z))
          (H.toSubmodule.mkQ ∘ v)) t := by
  letI := rationalChainComodule (c) (determinantCoefficientComodule (c) (Y).coaction hB m) j
  rw [relativePairTensorCochainIso_inv_eval,
    compactRelativeDualityTerm_projection H P Q hP hi hB hinc hder hQ (Y) htrace D hD i₀ h₀ h]

end ClassicalFPP.LieCochain
