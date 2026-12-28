import ClassicalFPP.CompactRelativeTermNaturality

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

private theorem inverseSquare {M M' N N' : ModuleCat.{u} ℂ}
    (a : M ≃ₗ[ℂ] N) (b : M' ≃ₗ[ℂ] N') (p : M ⟶ M') (q : N ⟶ N')
    (h : ∀ x, b (p x) = q (a x)) :
    a.symm.toModuleIso.hom ≫ p = q ≫ b.symm.toModuleIso.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change p (a.symm x) = b.symm (q x)
  apply b.injective
  rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [DecidableEq ι]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion)
  (htrace : ∀ x : H, LinearMap.trace ℂ (g ⧸ H.toSubmodule) (quotientAdjointLieHom H x) = 0)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "W" => g ⧸ H.toSubmodule
local notation "topDegree" => Module.finrank ℂ (W)
variable {Y Y' : Representations.{u} P} (f : Y ⟶ Y')

local notation "fL" => relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ f

section Homology

variable (hAmbient : ∀ x : g, LinearMap.trace ℂ g (LieAlgebra.ad ℂ g x) = 0)

local notation "int" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "tr" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral
  H P Q hP hi hB hinc hder hQ (int)
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀) hAmbient
local notation "I" => fun V ↦ compactRelativeHomologyIsoCohomology
  H P Q hP hi hB hinc hder hQ V D hD i₀ h₀ hAmbient
local notation "e₀" => fun V ↦ compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ V (tr) D hD i₀ h₀
local notation "cmap" => compactPairRelativeCoefficientChainMap H P Q hP hi hB
  (compactRelativeDeterminantMap H P Q hP hi hB hinc hder (tr) f)

set_option maxHeartbeats 1000000 in
/-- The inverse complementary duality on relative homology and cohomology
commutes with homology maps induced by a morphism of coefficients. -/
theorem compactRelativeHomologyIsoCohomology_inv_naturality {j k : ℕ} (h : j + k = topDegree) :
    (I Y j k h).inv ≫ HomologicalComplex.homologyMap (cmap) j =
      HomologicalComplex.homologyMap (fL) k ≫ (I Y' j k h).inv := by
  unfold compactRelativeHomologyIsoCohomology
  apply complementaryHomologyIso_inv_naturality
  exact inverseSquare (e₀ Y h) (e₀ Y' h) ((cmap).f j) ((fL).f k)
    (compactRelativeDualityTerm_natural H P Q hP hi hB hinc hder hQ (tr) D hD i₀ h₀ f h)

end Homology

end ClassicalFPP.LieCochain
