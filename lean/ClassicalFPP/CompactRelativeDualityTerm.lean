import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.CompactRelativeDualDeterminant
import ClassicalFPP.CompactPairExterior
import ClassicalFPP.RelativePairCohomology

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

universe u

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
  (hQ : Function.Surjective Q.inclusion) (Y : Representations.{u} P)
  (htrace : ∀ x : H, LinearMap.trace ℂ (g ⧸ H.toSubmodule) (quotientAdjointLieHom H x) = 0)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "W" => g ⧸ H.toSubmodule
local notation "m" => Module.finrank ℂ (W)
local notation "c" => quotientAdjointComodule H P Q hi hB
local notation "Yt" => Representations.tensorProduct
  (compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace) Y hB
local notation "K" => compactPairRelativeChainComplex H P Q hP hi hB (Yt)
local notation "L" => relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ

section

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {a b : TauCeti.Comodule ℂ B V}

private abbrev quotientSpace (r : TauCeti.Comodule ℂ B V) :=
  letI := r
  V ⧸ CompactHecke.coinvariantRelations B V

private def quotientCongr (h : a = b) : quotientSpace a ≃ₗ[ℂ] quotientSpace b := by
  cases h
  exact LinearEquiv.refl ℂ _

private theorem quotientCongr_mkQ (h : a = b) (v : V) :
    quotientCongr h (letI := a; (CompactHecke.coinvariantRelations B V).mkQ v) =
      (letI := b; (CompactHecke.coinvariantRelations B V).mkQ v) := by
  cases h
  rfl

end

private theorem determinantChain_coaction (j : ℕ) :
    rationalChainComodule (c) (Yt).coaction j =
      rationalChainComodule (c) (determinantCoefficientComodule (c) Y.coaction hB m) j := by
  have e : (Yt).coaction = determinantCoefficientComodule (c) Y.coaction hB m := by
    refine (Representations.tensorProduct_coaction _ Y hB).trans ?_
    unfold compactRelativeDualDeterminant
    rw [Representations.coaction_ofCoefficients]
    rfl
  rw [e]
  rfl

local notation "eqD" => determinantChain_coaction H P Q hP hi hB hinc hder Y htrace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 340000 in
/-- Complementary contraction identifies the actual compact relative chain term
with the relative cochain term in complementary degree. -/
def compactRelativeDualityTerm {j k : ℕ} (h : j + k = m) : (K).X j ≃ₗ[ℂ] (L).X k := by
  letI := Y.coaction
  letI := (relativeExteriorGKModule H P Q hP hi hB hinc hder k).coaction
  exact (compactPairExteriorEquiv H P Q hP hi hB hinc hder (Yt) hQ j).trans
    ((quotientCongr (eqD j)).trans
      ((compactDeterminantCochainEquiv (c) Y.coaction hB D hD i₀ h₀ rfl h).trans
        ((homAlongCoaction (relativeExterior_coaction H P Q hP hi hB hinc hder k).symm
          (rfl : Y.coaction = Y.coaction)).trans
          (relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y k))))

/-- On an absolute representative, the actual compact duality term is contraction
after passage to the relative quotient and normalized rational averaging. -/
theorem compactRelativeDualityTerm_projection {j k : ℕ} (h : j + k = m)
    (z : Chains g (Yt).V j) (v : Fin k → g) :
    letI := rationalChainComodule (c) (determinantCoefficientComodule (c) Y.coaction hB m) j
    ((compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ Y htrace D hD i₀ h₀ h)
      (compactPairRelativeChainProjection H P Q hP hi hB (Yt) j z)).val v =
        determinantChainContraction m j k
          (CompactHecke.averageAtTrivial D hD i₀ (quotientChainMap H.toSubmodule j z))
          (H.toSubmodule.mkQ ∘ v) := by
  letI := rationalChainComodule (c) (determinantCoefficientComodule (c) Y.coaction hB m) j
  letI := exteriorPowerComodule (c) k
  letI := Y.coaction
  let F := compactDeterminantCochainEquiv (c) Y.coaction hB D hD i₀ h₀ rfl h
  have he₀ := compactPairExteriorEquiv_projection H P Q hP hi hB hinc hder (Yt) hQ j z
  have he := (congrArg (quotientCongr (eqD j)) he₀).trans
    (quotientCongr_mkQ (eqD j) (quotientChainMap H.toSubmodule j z))
  have hf := congrArg (fun t ↦
    (F t).toLinearMap (exteriorPower.ιMulti ℂ k (H.toSubmodule.mkQ ∘ v))) he
  have hc := congrArg (fun f : Cochain (W) Y.V k ↦ f (H.toSubmodule.mkQ ∘ v))
    (compactDeterminantCochainEquiv_mkQ (c) Y.coaction hB D hD i₀ h₀ rfl h
      (quotientChainMap H.toSubmodule j z))
  exact hf.trans hc

end ClassicalFPP.LieCochain
