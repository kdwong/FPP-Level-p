import ClassicalFPP.RelativePairCoinvariantHomology

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B) (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (hQ : Function.Surjective Q.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [EnoughProjectives (Representations.{u} P)]

local notation "C" => coinvariantFunctor P
local notation "R" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ
local notation "E" => relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ
local notation "Rel" => compactPairRelativeChainComplex H P Q hP hi hB
local notation "RC" => relativePairCoinvariantHomologyIso H P Q hP hi hB hinc hder hQ l hl h₁

/-- The standard-resolution identification of the existing derived
simultaneous coinvariants with actual compact relative homology. -/
def relativePairDerivedCoinvariantIso (X : Representations.{u} P) (n : ℕ) :
    ((C).leftDerived n).obj X ≅ (Rel X).homology n :=
  ((R X l hl h₁).isoLeftDerivedObj (C) n) ≪≫ HomologicalComplex.homologyMapIso (Iso.symm (E X)) n

local notation "D" => relativePairDerivedCoinvariantIso H P Q hP hi hB hinc hder hQ l hl h₁

/-- Every previously established resolution comparison factors through
the same standard derived-coinvariant isomorphism. -/
theorem relativePairCoinvariantHomologyIso_factor (X : Representations.{u} P)
    (J : ProjectiveResolution X) (n : ℕ) :
    J.isoLeftDerivedObj (C) n ≪≫ RC X J n = D X n := by
  apply Iso.ext
  change (J.isoLeftDerivedObj (C) n).hom ≫
      ((J.isoLeftDerivedObj (C) n).inv ≫ ((R X l hl h₁).isoLeftDerivedObj (C) n).hom ≫
        HomologicalComplex.homologyMap (E X).inv n) =
    ((R X l hl h₁).isoLeftDerivedObj (C) n).hom ≫ HomologicalComplex.homologyMap (E X).inv n
  exact Iso.hom_inv_id_assoc _ _

/-- The standard derived-to-relative comparison is natural in arbitrary
coefficient morphisms, with the actual compact relative coefficient map. -/
theorem relativePairDerivedCoinvariantIso_naturality {X X' : Representations.{u} P}
    (f : X ⟶ X') (n : ℕ) :
    ((C).leftDerived n).map f ≫ (D X' n).hom = (D X n).hom ≫
      HomologicalComplex.homologyMap (compactPairRelativeCoefficientChainMap H P Q hP hi hB f) n := by
  let J := R X l hl h₁
  let J' := R X' l hl h₁
  let ψ := relativePairArbitraryResolutionHom H P Q hP hi hB hinc hder hQ X f l hl h₁
  let m := HomologicalComplex.homologyMap
    (((C).mapHomologicalComplex (ComplexShape.down ℕ)).map ψ.hom) n
  let a := J.isoLeftDerivedObj (C) n
  let a' := J'.isoLeftDerivedObj (C) n
  let r₀ := RC X J n
  let r₁ := RC X' J' n
  let c := HomologicalComplex.homologyMap (compactPairRelativeCoefficientChainMap H P Q hP hi hB f) n
  have hψ : ψ.hom.f 0 ≫ J'.π.f 0 = J.π.f 0 ≫ f :=
    ψ.hom_f_zero_comp_π_f_zero.trans
      (congrArg (fun t ↦ J.π.f 0 ≫ t) (ChainComplex.single₀_map_f_zero f))
  have ha : ((C).leftDerived n).map f ≫ a'.hom = a.hom ≫ m :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality f J J' ψ.hom hψ (C) n
  have hr : m ≫ r₁.hom = r₀.hom ≫ c :=
    relativePairCoinvariantHomologyIso_naturality H P Q hP hi hB hinc hder hQ l hl h₁ f J J' ψ n
  have hx : (D X n).hom = a.hom ≫ r₀.hom :=
    (congrArg (fun eta ↦ eta.hom)
      (relativePairCoinvariantHomologyIso_factor H P Q hP hi hB hinc hder hQ l hl h₁ X J n)).symm
  have hy : (D X' n).hom = a'.hom ≫ r₁.hom :=
    (congrArg (fun eta ↦ eta.hom)
      (relativePairCoinvariantHomologyIso_factor H P Q hP hi hB hinc hder hQ l hl h₁ X' J' n)).symm
  calc
    _ = ((C).leftDerived n).map f ≫ (a'.hom ≫ r₁.hom) := congrArg (((C).leftDerived n).map f ≫ ·) hy
    _ = (a.hom ≫ m) ≫ r₁.hom := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r₁.hom) ha)
    _ = a.hom ≫ (r₀.hom ≫ c) := (Category.assoc _ _ _).trans (congrArg (a.hom ≫ ·) hr)
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) hx.symm)

end ClassicalFPP.LieCochain
