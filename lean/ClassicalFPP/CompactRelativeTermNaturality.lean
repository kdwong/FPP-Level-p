import ClassicalFPP.CompactRelativeHomologyDuality
import ClassicalFPP.CompactPairExteriorNaturality
import ClassicalFPP.CompactDeterminantNaturality
import ClassicalFPP.RelativePairCoefficientCochainMap

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

open private quotientSpace quotientCongr determinantChain_coaction
  from ClassicalFPP.CompactRelativeDualityTerm

universe u

private theorem quotientCongr_map {B U V : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {a a' : TauCeti.Comodule ℂ B U} {b b' : TauCeti.Comodule ℂ B V}
    (ha : a = a') (hb : b = b') (f : linearIntertwiners a b) (g : linearIntertwiners a' b')
    (hf : (letI := a; letI := b; f.toLinearMap) = (letI := a'; letI := b'; g.toLinearMap))
    (x : quotientSpace a) :
    quotientCongr hb (letI := a; letI := b; CompactHecke.coinvariantMap f x) =
      (letI := a'; letI := b'; CompactHecke.coinvariantMap g (quotientCongr ha x)) := by
  cases ha
  cases hb
  letI := a
  letI := b
  obtain ⟨y, rfl⟩ := (CompactHecke.coinvariantRelations B U).mkQ_surjective x
  exact congrArg (CompactHecke.coinvariantRelations B V).mkQ (LinearMap.congr_fun hf y)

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
local notation "c" => quotientAdjointComodule H P Q hi hB
local notation "Det" => compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace
local notation "tw" => fun V ↦ Representations.tensorProduct (Det) V hB

variable {Y Y' : Representations.{u} P} (f : Y ⟶ Y')

local notation "f₀" => Representations.toComoduleHom (Representations.morphism_intertwines f)
local notation "fDet" => determinantCoefficientHom (c) Y.coaction Y'.coaction hB (topDegree) (f₀)

private theorem determinant_coaction (V : Representations.{u} P) :
    (tw V).coaction = determinantCoefficientComodule (c) V.coaction hB topDegree := by
  refine (Representations.tensorProduct_coaction _ V hB).trans ?_
  unfold compactRelativeDualDeterminant
  rw [Representations.coaction_ofCoefficients]
  rfl

local notation "eqD" => determinantChain_coaction H P Q hP hi hB hinc hder

set_option maxHeartbeats 600000 in
/-- The morphism obtained by tensoring a pair morphism with the dual determinant line. -/
def compactRelativeDeterminantMap : (tw Y) ⟶ (tw Y') := by
  let _ := determinantCoefficientComodule (c) Y.coaction hB (topDegree)
  let _ := determinantCoefficientComodule (c) Y'.coaction hB (topDegree)
  let F := (fDet)
  refine Representations.ofMap F.toLinearMap ⟨?_, ?_⟩
  swap
  · unfold Representations.coact
    rw [determinant_coaction, determinant_coaction]
    exact F.map_coact.symm
  intro x w
  have h : F.toLinearMap.comp ((tw Y).action x) = ((tw Y').action x).comp F.toLinearMap := by
    apply TensorProduct.ext'
    intro ω v
    simp only [LinearMap.comp_apply]
    change F.toLinearMap (0 ⊗ₜ[ℂ] v + ω ⊗ₜ[ℂ] Y.action x v) =
      0 ⊗ₜ[ℂ] (Representations.linearMap f v) + ω ⊗ₜ[ℂ] Y'.action x (Representations.linearMap f v)
    simp only [TensorProduct.zero_tmul, zero_add]
    exact congrArg (fun a : Y'.V ↦ ω ⊗ₜ[ℂ] a) ((Representations.morphism_intertwines f).1 x v)
  exact LinearMap.congr_fun h w

local notation "ft" => compactRelativeDeterminantMap H P Q hP hi hB hinc hder htrace f
local notation "E" => fun V ↦ compactPairExteriorEquiv H P Q hP hi hB hinc hder (tw V) hQ
local notation "F" => fun V ↦ compactDeterminantCochainEquiv (c) (Representations.coaction V) hB D hD i₀ h₀ (m := topDegree) rfl
local notation "e" => fun V ↦ compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ V htrace D hD i₀ h₀
local notation "fC" => compactPairRelativeCoefficientChainMap H P Q hP hi hB (ft)
local notation "fL" => relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Complementary contraction on the actual relative terms commutes with morphisms of coefficients. -/
theorem compactRelativeDualityTerm_natural {j k : ℕ} (h : j + k = topDegree)
    (x : (compactPairRelativeChainComplex H P Q hP hi hB (tw Y)).X j) :
    e Y' h (((fC).f j).hom x) = ((fL).f k).hom (e Y h x) := by
  let V := tw Y
  let V' := tw Y'
  let _ := rationalChainComodule (c) V.coaction j
  let _ := rationalChainComodule (c) V'.coaction j
  let f' := Representations.toComoduleHom (Representations.morphism_intertwines (ft))
  let Fz := exteriorCoefficientHom (c) V.coaction V'.coaction f' j
  have he : E Y' j (((fC).f j).hom x) = CompactHecke.coinvariantMap Fz (E Y j x) :=
    compactPairExteriorEquiv_naturality H P Q hP hi hB hinc hder hQ (ft) j x
  let A := determinantCoefficientComodule (c) Y.coaction hB topDegree
  let A' := determinantCoefficientComodule (c) Y'.coaction hB topDegree
  let Gz := exteriorCoefficientHom (c) A A' (fDet) j
  let _ := rationalChainComodule (c) A j
  let _ := rationalChainComodule (c) A' j
  have eV : rationalChainComodule (c) V.coaction j = rationalChainComodule (c) A j :=
    eqD Y htrace j
  have eV' : rationalChainComodule (c) V'.coaction j = rationalChainComodule (c) A' j :=
    eqD Y' htrace j
  let q := @quotientCongr B (inferInstance : CommRing B) (inferInstance : HopfAlgebra ℂ B)
    (Chains (W) V.V j) TensorProduct.addCommGroup (inferInstance : Module ℂ (Chains (W) V.V j))
    (rationalChainComodule (c) V.coaction j) (rationalChainComodule (c) A j) eV
  let q' := @quotientCongr B (inferInstance : CommRing B) (inferInstance : HopfAlgebra ℂ B)
    (Chains (W) V'.V j) TensorProduct.addCommGroup (inferInstance : Module ℂ (Chains (W) V'.V j))
    (rationalChainComodule (c) V'.coaction j) (rationalChainComodule (c) A' j) eV'
  have he' :=
    (congrArg q' he).trans
      (@quotientCongr_map B (Chains (W) V.V j) (Chains (W) V'.V j)
        (inferInstance : CommRing B) (inferInstance : HopfAlgebra ℂ B)
        TensorProduct.addCommGroup (inferInstance : Module ℂ (Chains (W) V.V j))
        TensorProduct.addCommGroup (inferInstance : Module ℂ (Chains (W) V'.V j))
        (rationalChainComodule (c) V.coaction j) (rationalChainComodule (c) A j)
        (rationalChainComodule (c) V'.coaction j) (rationalChainComodule (c) A' j)
        eV eV' Fz Gz rfl (E Y j x))
  apply Subtype.ext
  apply AlternatingMap.ext
  intro w
  have hf := relativePairCoefficientMap_apply H P Q hP hi hB hinc hder hQ f k (e Y h x) w
  refine Eq.trans ?_ hf.symm
  let _ := exteriorPowerComodule (c) k
  let _ := Y.coaction
  let _ := Y'.coaction
  let v : Fin k → W := fun i ↦ H.toSubmodule.mkQ (w i)
  change ((F Y' h) (q' (E Y' j (((fC).f j).hom x)))).toLinearMap (exteriorPower.ιMulti ℂ k v) =
    Representations.linearMap f (((F Y h) (q (E Y j x))).toLinearMap (exteriorPower.ιMulti ℂ k v))
  rw [he']
  exact compactDeterminantCochainEquiv_natural (c) Y.coaction Y'.coaction hB D hD i₀ h₀
    (f₀) rfl h (q (E Y j x)) v

end ClassicalFPP.LieCochain
