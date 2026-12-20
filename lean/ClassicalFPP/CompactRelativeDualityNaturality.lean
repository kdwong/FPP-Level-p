import ClassicalFPP.CompactRelativeHomologyDuality
import ClassicalFPP.CompactPairExteriorNaturality
import ClassicalFPP.CompactDeterminantNaturality
import ClassicalFPP.RelativePairCoefficientCochainMap

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [DecidableEq ι]
  (H : LieSubalgebra ℂ g) (P : AlgebraicPair B g) (Q : AlgebraicPair B H)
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
local notation "c" => quotientAdjointComodule H P Q hi hB
local notation "Det" => compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace
local notation "tw" => fun V ↦ PairModule.tensorProduct (Det) V hB

variable {Y Y' : PairModule.{u} P} (f : Y ⟶ Y')

local notation "f₀" => PairModule.toComoduleHom (PairModule.morphism_intertwines f)
local notation "fDet" => determinantCoefficientHom (c) Y.coaction Y'.coaction hB (topDegree) (f₀)

set_option maxHeartbeats 600000 in
/-- The morphism obtained by tensoring a pair morphism with the dual determinant line. -/
def compactRelativeDeterminantMap : (tw Y) ⟶ (tw Y') := by
  let _ := determinantCoefficientComodule (c) Y.coaction hB (topDegree)
  let _ := determinantCoefficientComodule (c) Y'.coaction hB (topDegree)
  let F := (fDet)
  refine PairModule.ofMap F.toLinearMap ⟨?_, F.map_coact.symm⟩
  intro x w
  have h : F.toLinearMap.comp ((tw Y).action x) = ((tw Y').action x).comp F.toLinearMap := by
    apply TensorProduct.ext'
    intro ω v
    simp only [LinearMap.comp_apply]
    change F.toLinearMap (0 ⊗ₜ[ℂ] v + ω ⊗ₜ[ℂ] Y.action x v) =
      0 ⊗ₜ[ℂ] (PairModule.linearMap f v) + ω ⊗ₜ[ℂ] Y'.action x (PairModule.linearMap f v)
    simp only [TensorProduct.zero_tmul, zero_add]
    exact congrArg (fun a : Y'.V ↦ ω ⊗ₜ[ℂ] a) ((PairModule.morphism_intertwines f).1 x v)
  exact LinearMap.congr_fun h w

local notation "ft" => compactRelativeDeterminantMap H P Q hP hi hB hinc hder htrace f
local notation "E" => fun V ↦ compactPairExteriorEquiv H P Q hP hi hB hinc hder (tw V) hQ
local notation "F" => fun V ↦ compactDeterminantCochainEquiv (c) (PairModule.coaction V) hB D hD i₀ h₀ (m := topDegree) rfl
local notation "e" => fun V ↦ compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ V htrace D hD i₀ h₀
local notation "fC" => compactPairRelativeCoefficientChainMap H P Q hP hi hB (ft)
local notation "fL" => relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ f

set_option maxHeartbeats 900000 in
/-- Complementary contraction on the actual relative terms commutes with morphisms of coefficients. -/
theorem compactRelativeDualityTerm_natural {j k : ℕ} (h : j + k = topDegree)
    (x : (compactPairRelativeChainComplex H P Q hP hi hB (tw Y)).X j) :
    e Y' h (((fC).f j).hom x) = ((fL).f k).hom (e Y h x) := by
  let V := tw Y
  let V' := tw Y'
  let _ := rationalChainComodule (c) V.coaction j
  let _ := rationalChainComodule (c) V'.coaction j
  let Fz := exteriorCoefficientHom (c) V.coaction V'.coaction (fDet) j
  have he : E Y' j (((fC).f j).hom x) = CompactHecke.coinvariantMap Fz (E Y j x) :=
    compactPairExteriorEquiv_naturality H P Q hP hi hB hinc hder hQ (ft) j x
  apply Subtype.ext
  apply AlternatingMap.ext
  intro w
  have hf := relativePairCoefficientMap_apply H P Q hP hi hB hinc hder hQ f k (e Y h x) w
  refine Eq.trans ?_ hf.symm
  let _ := exteriorPowerComodule (c) k
  let _ := Y.coaction
  let _ := Y'.coaction
  let v : Fin k → W := fun i ↦ H.toSubmodule.mkQ (w i)
  change ((F Y' h) (E Y' j (((fC).f j).hom x))).toLinearMap (exteriorPower.ιMulti ℂ k v) =
    PairModule.linearMap f (((F Y h) (E Y j x)).toLinearMap (exteriorPower.ιMulti ℂ k v))
  rw [he]
  exact compactDeterminantCochainEquiv_natural (c) Y.coaction Y'.coaction hB D hD i₀ h₀
    (f₀) rfl h (E Y j x) v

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
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((cmap).f j).hom ((e₀ Y h).symm x) =
    (e₀ Y' h).symm (((fL).f k).hom x)
  apply (e₀ Y' h).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (compactRelativeDualityTerm_natural H P Q hP hi hB hinc hder hQ (tr) D hD i₀ h₀
    f h ((e₀ Y h).symm x)).trans (congrArg ((fL).f k).hom ((e₀ Y h).apply_symm_apply x))

end Homology

end ClassicalFPP.LieCochain

