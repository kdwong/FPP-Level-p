import ClassicalFPP.PairHermitianDualHomology
import ClassicalFPP.PairHermitianDualResolution
import ClassicalFPP.ResolutionExtensionComparison
import ClassicalFPP.HomologyExactComparison

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "Op" => HomologicalComplex.opFunctor (Representations P) (ComplexShape.down ℕ)
local notation "Dc" => Functor.mapHomologicalComplex (D) (ComplexShape.up ℕ)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
theorem restrictedHermitianDual_homologyIso_naturality
    {K L : ChainComplex (Representations.{u} P) ℕ} (f : K ⟶ L) (n : ℕ) :
    (D).map (HomologicalComplex.homologyMap f n).op ≫
      (restrictedHermitianDual_homologyIso γ hB hP l hl h₁ K n).hom =
    (restrictedHermitianDual_homologyIso γ hB hP l hl h₁ L n).hom ≫
      HomologicalComplex.homologyMap ((Dc).map ((Op).map f.op)) n := by
  let _ : (D).PreservesHomology := restrictedHermitianDualFunctor_preservesHomology γ hB hP l hl h₁
  have hOp := (HomologicalComplex.homologyOpNatIso (Representations P) (.down ℕ) n).inv.naturality f.op
  change (HomologicalComplex.homologyMap f n).op ≫ (K.homologyOp n).inv =
    (L.homologyOp n).inv ≫ HomologicalComplex.homologyMap ((Op).map f.op) n at hOp
  have hMap := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map ((Op).map f.op)) (D)
  change (D).map (HomologicalComplex.homologyMap ((Op).map f.op) n) ≫
      ((K.op.sc n).mapHomologyIso (D)).inv =
    ((L.op.sc n).mapHomologyIso (D)).inv ≫
      HomologicalComplex.homologyMap ((Dc).map ((Op).map f.op)) n at hMap
  dsimp only [restrictedHermitianDual_homologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, hOp, Functor.map_comp, Category.assoc, hMap]
  rw [Category.assoc]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
theorem restrictedHermitianDual_injectiveResolution_ι_zero
    {X : Representations.{u} P} (J : ProjectiveResolution X) :
    (restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ X J).ι.f 0 =
      (D).map (J.π.f 0).op := by
  dsimp only [restrictedHermitianDual_injectiveResolution]
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

section Restriction

variable {k : Type u} [LieRing k] [LieAlgebra ℂ k] {P₀ : GKCoordinates B k} [P₀.Presentation]
  (γ₀ : PairConjugation P₀) (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)
  (R : Representations.{u} P ⥤ Representations.{u} P₀) [R.Additive] [R.PreservesHomology]

local notation "D₀" => restrictedHermitianDualFunctor γ₀ hB hP₀

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical identification of dual homology with cohomology of the
termwise dual commutes with exact restriction of the Lie action. -/
theorem restrictedHermitianDual_homologyIso_restriction
    (e : D ⋙ R ≅ R.op ⋙ D₀) (K : ChainComplex (Representations.{u} P) ℕ) (n : ℕ) :
    R.map (restrictedHermitianDual_homologyIso γ hB hP l hl h₁ K n).hom ≫
      ((((Dc).obj K.op).sc n).mapHomologyIso R).inv ≫
      HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso e (.up ℕ)).hom.app K.op) n =
    e.hom.app (op (K.homology n)) ≫ (D₀).map (((K.sc n).mapHomologyIso R).hom).op ≫
      (restrictedHermitianDual_homologyIso γ₀ hB hP₀ l hl h₁
        ((R.mapHomologicalComplex (.down ℕ)).obj K) n).hom := by
  let _ := HomologyComparison.preservesHomology_op R
  let _ := restrictedHermitianDualFunctor_preservesHomology γ hB hP l hl h₁
  let _ := restrictedHermitianDualFunctor_preservesHomology γ₀ hB hP₀ l hl h₁
  exact HomologyComparison.dual_homology_restriction (K.sc n) R (D) (D₀) e

variable [R.PreservesProjectiveObjects] [R.PreservesInjectiveObjects]

local notation "Jd" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁
local notation "Jd₀" => restrictedHermitianDual_injectiveResolution γ₀ hB hP₀ l hl h₁

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
/-- The termwise comparison between restricting a dual resolution and dualizing
the restricted resolution identifies their coaugmentations in degree zero. -/
theorem restrictedHermitianDual_injectiveResolution_restrict_ι_zero
    (e : D ⋙ R ≅ R.op ⋙ D₀) (X : Representations.{u} P) (J : ProjectiveResolution X) :
    (RightDerived.mapInjectiveResolution R (Jd X J)).ι.f 0 ≫
        ((Functor.mapHomologicalComplexCompIso e (.up ℕ)).hom.app J.complex.op).f 0 =
      e.hom.app (op X) ≫ (Jd₀ (R.obj X) (R.mapProjectiveResolution J)).ι.f 0 := by
  rw [mapInjectiveResolution_coaugmentation_zero, restrictedHermitianDual_injectiveResolution_ι_zero,
    restrictedHermitianDual_injectiveResolution_ι_zero, LeftDerived.mapProjectiveResolution_augmentation_zero]
  exact e.hom.naturality (J.π.f 0).op

end Restriction

end ClassicalFPP.Representations
