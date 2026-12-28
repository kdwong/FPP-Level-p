import ClassicalFPP.RelativePairCoinvariantHomology

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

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
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [EnoughProjectives (Representations.{u} P)]
  (Y : Representations.{u} P) (J : ProjectiveResolution Y)

local notation "F" => coinvariantFunctor P
local notation "Fc" => Functor.mapHomologicalComplex (F) (ComplexShape.down ℕ)
local notation "J₀" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ Y l hl h₁
local notation "E" => relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y

/-- The standard relative-chain comparison from the coinvariants of a
projective resolution, using the canonical lift of the identity. -/
def relativePairCoinvariantResolutionComparison :
    (Fc).obj J.complex ⟶ compactPairRelativeChainComplex H P Q hP hi hB Y :=
  (Fc).map (ProjectiveResolution.lift (𝟙 Y) J (J₀)) ≫ (E).inv

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every augmented lift of the identity induces the actual relative homology comparison. -/
theorem relativePairCoinvariantHomologyIso_hom_eq_of_lift
    (φ : J.complex ⟶ (J₀).complex)
    (hφ : φ.f 0 ≫ (J₀).π.f 0 = J.π.f 0) (n : ℕ) :
    (relativePairCoinvariantHomologyIso H P Q hP hi hB hinc hder hQ l hl h₁ Y J n).hom =
      HomologicalComplex.homologyMap ((Fc).map φ ≫ (E).inv) n := by
  let a := J.isoLeftDerivedObj (F) n
  let b := (J₀).isoLeftDerivedObj (F) n
  have hn := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 Y) J (J₀) φ
    (hφ.trans (Category.comp_id _).symm) (F) n
  have hn' : b.hom = a.hom ≫ HomologicalComplex.homologyMap ((Fc).map φ) n := by
    change ((F).leftDerived n).map (𝟙 Y) ≫ b.hom =
      a.hom ≫ HomologicalComplex.homologyMap ((Fc).map φ) n at hn
    rw [((F).leftDerived n).map_id, Category.id_comp] at hn
    exact hn
  have hc : a.inv ≫ b.hom = HomologicalComplex.homologyMap ((Fc).map φ) n := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using congrArg (a.inv ≫ ·) hn'
  change a.inv ≫ b.hom ≫ HomologicalComplex.homologyMap (E).inv n = _
  rw [← Category.assoc, hc, ← HomologicalComplex.homologyMap_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The existing relative homology isomorphism is induced by the standard
comparison on complexes, with no additional normalization. -/
theorem relativePairCoinvariantHomologyIso_hom_eq (n : ℕ) :
    (relativePairCoinvariantHomologyIso H P Q hP hi hB hinc hder hQ l hl h₁ Y J n).hom =
      HomologicalComplex.homologyMap
        (relativePairCoinvariantResolutionComparison H P Q hP hi hB hinc hder hQ l hl h₁ Y J) n := by
  exact relativePairCoinvariantHomologyIso_hom_eq_of_lift H P Q hP hi hB hinc hder hQ l hl h₁ Y J
    (ProjectiveResolution.lift (𝟙 Y) J (J₀))
    ((ProjectiveResolution.lift_commutes_zero (𝟙 Y) J (J₀)).trans (Category.comp_id _)) n

/-- The actual relative homology isomorphism maps each cycle class to
the class of its standard relative-chain representative. -/
theorem relativePairCoinvariantHomologyIso_apply_cycle (n : ℕ)
    (z : ((Fc).obj J.complex).cycles n) :
    (relativePairCoinvariantHomologyIso H P Q hP hi hB hinc hder hQ l hl h₁ Y J n).hom
        (((Fc).obj J.complex).homologyπ n z) =
      (compactPairRelativeChainComplex H P Q hP hi hB Y).homologyπ n
        (HomologicalComplex.cyclesMap
          (relativePairCoinvariantResolutionComparison H P Q hP hi hB hinc hder hQ l hl h₁ Y J) n z) := by
  rw [relativePairCoinvariantHomologyIso_hom_eq]
  exact congrArg (fun f ↦ f z) (HomologicalComplex.homologyπ_naturality
    (relativePairCoinvariantResolutionComparison H P Q hP hi hB hinc hder hQ l hl h₁ Y J) n)

end ClassicalFPP.LieCochain
