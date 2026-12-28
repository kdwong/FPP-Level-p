import ClassicalFPP.CompactPairExterior

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

section ExteriorQuotient

variable {G U U' : Type*} [AddCommGroup G] [Module ℂ G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']

local instance quotientNaturalityChainsAddGroup {A V : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup V] [Module ℂ V] (j : ℕ) : AddCommGroup (Chains A V j) :=
  TensorProduct.addCommGroup

private theorem quotientChainMap_coefficient (S : Submodule ℂ G) (j : ℕ) (f : U →ₗ[ℂ] U') :
    (quotientChainMap S j).comp (exteriorChainMap LinearMap.id f j) =
      (exteriorChainMap LinearMap.id f j).comp (quotientChainMap S j) := by
  exact chainMap_ext (fun v u ↦ by
    simp only [LinearMap.comp_apply, exteriorChainMap_apply, quotientChainMap_apply,
      LinearMap.id_apply])

end ExteriorQuotient

local instance exteriorNaturalityChainsAddGroup {A V : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup V] [Module ℂ V] (j : ℕ) : AddCommGroup (Chains A V j) :=
  TensorProduct.addCommGroup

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
  (hQ : Function.Surjective Q.inclusion)

variable {Y Y' : Representations.{u} P} (f : Y ⟶ Y')

local notation "W" => g ⧸ H.toSubmodule
local notation "c" => quotientAdjointComodule H P Q hi hB
local notation "E" => fun V ↦ compactPairExteriorEquiv H P Q hP hi hB hinc hder V hQ
local notation "F" => compactPairRelativeCoefficientChainMap H P Q hP hi hB f
local notation "f₀" => Representations.toComoduleHom (Representations.morphism_intertwines f)
local notation "fW" => exteriorCoefficientHom (c) Y.coaction Y'.coaction (f₀)
local notation "p" => fun V ↦ compactPairRelativeChainProjection H P Q hP hi hB V

set_option maxHeartbeats 750000 in
/-- The passage from relative compact chains to the quotient exterior power
commutes with a morphism of coefficients. -/
theorem compactPairExteriorEquiv_naturality (j : ℕ)
    (x : (compactPairRelativeChainComplex H P Q hP hi hB Y).X j) :
    letI := rationalChainComodule (c) Y.coaction j
    letI := rationalChainComodule (c) Y'.coaction j
    E Y' j (((F).f j).hom x) =
      CompactHecke.coinvariantMap (fW j) (E Y j x) := by
  let _ := rationalChainComodule (c) Y.coaction j
  let _ := rationalChainComodule (c) Y'.coaction j
  let q := (CompactHecke.coinvariantRelations B (Chains (W) Y.V j)).mkQ
  let q' := (CompactHecke.coinvariantRelations B (Chains (W) Y'.V j)).mkQ
  let t := exteriorChainMap (LinearMap.id : g →ₗ[ℂ] g) (Representations.linearMap f) j
  obtain ⟨a, ha⟩ := compactPairRelativeChainProjection_surjective H P Q hP hi hB Y j x
  have hF : ((F).f j).hom x = p Y' j (t a) :=
    (congrArg ((F).f j).hom ha.symm).trans
      (compactPairRelativeCoefficientChainMap_projection H P Q hP hi hB f j a)
  have hE : E Y j x = q (quotientChainMap H.toSubmodule j a) :=
    (congrArg (E Y j) ha.symm).trans
      (compactPairExteriorEquiv_projection H P Q hP hi hB hinc hder Y hQ j a)
  have hnat : (quotientChainMap H.toSubmodule j).comp t =
      ((fW j).toLinearMap).comp (quotientChainMap H.toSubmodule j) := by
    rw [exteriorCoefficientHom_toLinearMap]
    exact quotientChainMap_coefficient H.toSubmodule j (Representations.linearMap f)
  calc
    E Y' j (((F).f j).hom x) =
      q' (quotientChainMap H.toSubmodule j (t a)) :=
      (congrArg (E Y' j) hF).trans
        (compactPairExteriorEquiv_projection H P Q hP hi hB hinc hder Y' hQ j (t a))
    _ = q' ((fW j).toLinearMap (quotientChainMap H.toSubmodule j a)) :=
      congrArg q' (LinearMap.congr_fun hnat a)
    _ = CompactHecke.coinvariantMap (fW j) (q (quotientChainMap H.toSubmodule j a)) := rfl
    _ = CompactHecke.coinvariantMap (fW j) (E Y j x) :=
      congrArg (CompactHecke.coinvariantMap (fW j)) hE.symm

end ClassicalFPP.LieCochain
