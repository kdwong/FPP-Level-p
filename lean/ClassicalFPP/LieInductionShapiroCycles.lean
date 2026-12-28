import ClassicalFPP.LieInductionShapiro
import ClassicalFPP.RelativePairCoinvariantCycles

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)

local notation "Ind" => lieInductionFunctor H P Q hP hi hinc hder
local notation "C₀" => coinvariantFunctor Q
local notation "C₁" => coinvariantFunctor P
local notation "σ" => ComplexShape.down ℕ
local notation "e" => lieInductionCoinvariantIso H P Q hP hi hinc hder
local notation "η" => Functor.rightUnitor (C₀) ≪≫ Iso.symm (e)

local instance shapiroCycleIndHomology : (Ind).PreservesHomology :=
  lieInduction_preservesHomology H P Q hP hi hinc hder
local instance shapiroCycleIndProjectives : (Ind).PreservesProjectiveObjects :=
  lieInduction_preservesProjectiveObjects H P Q hP hi hinc hder

variable [EnoughProjectives (Representations.{u} Q)] [EnoughProjectives (Representations.{u} P)]
  (Z : Representations.{u} Q) (J : ProjectiveResolution Z)

local notation "IJ" => Functor.mapProjectiveResolution (Ind) J
local notation "CQJ" => Functor.obj (Functor.mapHomologicalComplex (C₀) (σ)) J.complex
local notation "CPIJ" => Functor.obj (Functor.mapHomologicalComplex (C₁) (σ)) (ProjectiveResolution.complex (IJ))
local notation "S" => lieInductionDerivedCoinvariantIso H P Q hP hi hinc hder

/-- The ordinary coinvariant Shapiro isomorphism applied to a prescribed
projective resolution, with its original inducing coefficient. -/
def lieInductionCoinvariantComplexIso : (CQJ) ≅ (CPIJ) :=
  (Functor.mapHomologicalComplexCompIso (η) (σ)).app J.complex

local notation "a" => lieInductionCoinvariantComplexIso H P Q hP hi hinc hder Z J

theorem lieInductionCoinvariantComplexIso_hom_f (n : ℕ) :
    (a).hom.f n = (e).inv.app (J.complex.X n) := by
  change (𝟙 _ ≫ (e).inv.app (J.complex.X n)) = _
  exact Category.id_comp _

/-- The inverse ordinary comparison sends the coefficient class to the
class of its actual inducing vector in each resolution term. -/
theorem lieInductionCoinvariantComplexIso_generator (n : ℕ) (v : (J.complex.X n).V) :
    (a).hom.f n ((coinvariantRelations (J.complex.X n)).mkQ v) =
      (coinvariantRelations ((Ind).obj (J.complex.X n))).mkQ
        (compactLieInducedGenerator H (J.complex.X n).action v) := by
  rw [lieInductionCoinvariantComplexIso_hom_f]
  let E := (e).app (J.complex.X n)
  let w := (coinvariantRelations ((Ind).obj (J.complex.X n))).mkQ
    (compactLieInducedGenerator H (J.complex.X n).action v)
  have h := lieInductionCoinvariantIso_generator H P Q hP hi hinc hder (J.complex.X n) v
  have hi := congrArg (fun f ↦ f w) E.hom_inv_id
  exact (congrArg E.inv h).symm.trans hi

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual derived Shapiro isomorphism is induced by the ordinary
coinvariant comparison on any prescribed projective resolution. -/
theorem lieInductionDerivedCoinvariantIso_homology (n : ℕ) :
    ((S) n).hom.app Z = (J.isoLeftDerivedObj (C₀) n).hom ≫
      HomologicalComplex.homologyMap (a).hom n ≫ ((IJ).isoLeftDerivedObj (C₁) n).inv := by
  rw [lieInductionDerivedCoinvariantIso_hom_app_resolution H P Q hP hi hinc hder Z J n]
  let K := (CQJ).sc n
  have hid : (K.mapHomologyIso (𝟭 (ModuleCat.{u} ℂ))).inv = 𝟙 _ := by
    exact (Iso.inv_eq_inv (K.mapHomologyIso (𝟭 (ModuleCat.{u} ℂ)))
      (Iso.refl K.homology)).2 (RightDerived.mapHomologyIso_id_hom K)
  change ((J.isoLeftDerivedObj (C₀) n).hom ≫
      (K.mapHomologyIso (𝟭 (ModuleCat.{u} ℂ))).inv ≫
      HomologicalComplex.homologyMap (a).hom n ≫ ((IJ).isoLeftDerivedObj (C₁) n).inv) = _
  rw [hid]
  rfl

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every augmented comparison with a projective resolution of the induced
module computes this same derived Shapiro map. No comparison is assumed invertible. -/
theorem lieInductionDerivedCoinvariantIso_homology_of_lift
    (K : ProjectiveResolution ((Ind).obj Z)) (φ : (IJ).complex ⟶ K.complex)
    (hφ : φ.f 0 ≫ K.π.f 0 = (IJ).π.f 0) (n : ℕ) :
    ((S) n).hom.app Z ≫ (K.isoLeftDerivedObj (C₁) n).hom =
      (J.isoLeftDerivedObj (C₀) n).hom ≫
        HomologicalComplex.homologyMap
          ((a).hom ≫ ((C₁).mapHomologicalComplex (σ)).map φ) n := by
  let b := (IJ).isoLeftDerivedObj (C₁) n
  have hn := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 ((Ind).obj Z))
    (IJ) K φ (hφ.trans (Category.comp_id _).symm) (C₁) n
  rw [((C₁).leftDerived n).map_id, Category.id_comp] at hn
  change (K.isoLeftDerivedObj (C₁) n).hom = b.hom ≫
    HomologicalComplex.homologyMap (((C₁).mapHomologicalComplex (σ)).map φ) n at hn
  have hc : b.inv ≫ (K.isoLeftDerivedObj (C₁) n).hom =
      HomologicalComplex.homologyMap (((C₁).mapHomologicalComplex (σ)).map φ) n := by
    exact (congrArg (b.inv ≫ ·) hn).trans (Iso.inv_hom_id_assoc b _)
  rw [lieInductionDerivedCoinvariantIso_homology]
  simp only [Category.assoc]
  rw [hc, ← HomologicalComplex.homologyMap_comp]

section Relative

variable [FiniteDimensional ℂ g]
  (M : LieSubalgebra ℂ g) (L : GKCoordinates B M) [L.Presentation]
  (hMP : (M.incl.toLinearMap.rTensor B).comp L.adjoint.coact = P.adjoint.coact.comp M.incl.toLinearMap)
  (hMinc : M.incl.comp L.inclusion = P.inclusion)
  (hL : Function.Surjective L.inclusion) (hB : AlgebraicPointsSeparate B)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "Kstd" => LieCochain.relativePairProjectiveResolutionArbitrary
  M P L hP hMP hB hMinc hder hL (Functor.obj (Ind) Z) l hl h₁
local notation "Rel" => LieCochain.compactPairRelativeChainComplex M P L hP hMP hB (Functor.obj (Ind) Z)
local notation "Erel" => LieCochain.relativePairTensorCoinvariantChainIso
  M P L hP hMP hB hMinc hder hL (Functor.obj (Ind) Z)

/-- The existing derived Shapiro map followed by the actual standard
relative-homology comparison, with no independently chosen isomorphism. -/
def lieInductionDerivedRelativeHomologyIso (n : ℕ) :
    ((C₀).leftDerived n).obj Z ≅ (Rel).homology n :=
  ((S) n).app Z ≪≫ (Kstd).isoLeftDerivedObj (C₁) n ≪≫
    HomologicalComplex.homologyMapIso (Erel).symm n

local notation "DR" => lieInductionDerivedRelativeHomologyIso H P Q hP hi hinc hder Z
  M L hMP hMinc hL hB l hl h₁

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any augmentation-preserving projective lift computes the actual
Shapiro map into the compact relative complex. This is an equality of
the established homology maps, not an additional comparison hypothesis. -/
theorem lieInductionDerivedRelativeHomologyIso_homology_of_lift
    (φ : (IJ).complex ⟶ (Kstd).complex)
    (hφ : φ.f 0 ≫ (Kstd).π.f 0 = (IJ).π.f 0) (n : ℕ) :
    (J.isoLeftDerivedObj (C₀) n).inv ≫ ((DR) n).hom =
      HomologicalComplex.homologyMap
        (((a).hom ≫ ((C₁).mapHomologicalComplex (σ)).map φ) ≫ (Erel).inv) n := by
  let b := J.isoLeftDerivedObj (C₀) n
  let m := (a).hom ≫ ((C₁).mapHomologicalComplex (σ)).map φ
  have hS := lieInductionDerivedCoinvariantIso_homology_of_lift H P Q hP hi hinc hder
    Z J (Kstd) φ hφ n
  calc
    _ = b.inv ≫ ((b.hom ≫ HomologicalComplex.homologyMap m n) ≫
        HomologicalComplex.homologyMap (Erel).inv n) := by
      change b.inv ≫ ((((S) n).hom.app Z ≫ ((Kstd).isoLeftDerivedObj (C₁) n).hom) ≫
        HomologicalComplex.homologyMap (Erel).inv n) = _
      exact congrArg (fun f ↦ b.inv ≫ (f ≫ HomologicalComplex.homologyMap (Erel).inv n)) hS
    _ = HomologicalComplex.homologyMap m n ≫ HomologicalComplex.homologyMap (Erel).inv n := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := (HomologicalComplex.homologyMap_comp m (Erel).inv n).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each prescribed source cycle represents its actual Shapiro image by
the displayed projective lift and the actual relative-chain comparison. -/
theorem lieInductionDerivedRelativeHomologyIso_apply_cycle
    (φ : (IJ).complex ⟶ (Kstd).complex)
    (hφ : φ.f 0 ≫ (Kstd).π.f 0 = (IJ).π.f 0) (n : ℕ)
    (ξ : (CQJ).cycles n) :
    ((DR) n).hom ((J.isoLeftDerivedObj (C₀) n).inv ((CQJ).homologyπ n ξ)) =
      (Rel).homologyπ n (HomologicalComplex.cyclesMap
        (((a).hom ≫ ((C₁).mapHomologicalComplex (σ)).map φ) ≫ (Erel).inv) n ξ) := by
  let m := ((a).hom ≫ ((C₁).mapHomologicalComplex (σ)).map φ) ≫ (Erel).inv
  have he := congrArg (fun f ↦ f ((CQJ).homologyπ n ξ))
    (lieInductionDerivedRelativeHomologyIso_homology_of_lift H P Q hP hi hinc hder
      Z J M L hMP hMinc hL hB l hl h₁ φ hφ n)
  exact he.trans (congrArg (fun f ↦ f ξ) (HomologicalComplex.homologyπ_naturality m n))

end Relative

end ClassicalFPP.RationalInduction
