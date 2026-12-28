import ClassicalFPP.BernsteinCompactRelativeHomology

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  [FiniteDimensional ℂ g] [EnoughProjectives (Representations.{u} Q)]
  (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (H : LieSubalgebra ℂ g) (M : GKCoordinates B H) [M.Presentation]
  (hi : (H.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp M.inclusion = Q.inclusion)
  (hder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  (hM : Function.Surjective M.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ

include hC hfull h₀ hinc hder hM hl h₁ in
set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of the relative chains with contragredient coefficients
induces an isomorphism of the corresponding Bernstein multiplicity spaces. -/
theorem bernsteinCompactHom_map_isIso_of_relativeChainMap
    {X X' : Representations.{u} Q} (f : X ⟶ X') (n : ℕ)
    (hf : letI : FiniteDimensional ℂ (restrictCompact r T).V :=
      inferInstanceAs (FiniteDimensional ℂ T.V)
      IsIso (LieCochain.compactPairRelativeCoefficientChainMap H Q M hQ hi hB
        ((tensorRight (finiteDualModule hB (restrictCompact r T)) hB).map f))) :
    IsIso (((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((DInd n).map f)) := by
  letI : FiniteDimensional ℂ (restrictCompact r T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let J := ProjectiveResolution.of X
  let J' := ProjectiveResolution.of X'
  let φ : ProjectiveResolution.Hom J J' f :=
    ⟨ProjectiveResolution.lift f J J', ProjectiveResolution.lift_commutes_zero f J J'⟩
  let F := LieCochain.compactPairRelativeCoefficientChainMap H Q M hQ hi hB
    ((tensorRight (finiteDualModule hB (restrictCompact r T)) hB).map f)
  have hF : IsIso F := hf
  have hhom : IsIso (HomologicalComplex.homologyMap F n) :=
    Functor.map_isIso (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) n) F
  have e := bernsteinCompactHomIsoRelativeHomology_naturality D hD hDfin S hS hSfin r hP hQ
    hC hB T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ f J J' φ n
  let E := bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ
    hC hB T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ X J n
  let E' := bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ
    hC hB T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ X' J' n
  have hE : IsIso E.hom := E.isIso_hom
  have hE' : IsIso E'.inv := E'.isIso_inv
  let p : ModuleCat.of ℂ (T ⟶ (DInd n).obj X) ⟶ ModuleCat.of ℂ (T ⟶ (DInd n).obj X') :=
    ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((DInd n).map f)
  have he : p ≫ E'.hom = E.hom ≫ HomologicalComplex.homologyMap F n := e
  have hp : p = (E.hom ≫ HomologicalComplex.homologyMap F n) ≫ E'.inv := by
    rw [← he, Category.assoc, E'.hom_inv_id, Category.comp_id]
  change IsIso p
  rw [hp]
  infer_instance

end ClassicalFPP.PairHecke
