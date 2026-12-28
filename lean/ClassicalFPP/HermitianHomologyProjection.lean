import ClassicalFPP.HermitianRestrictionOnHomology
import ClassicalFPP.HermitianProjectionComparison

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B 𝔤 k : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing k] [LieAlgebra ℂ k]
  {P : GKCoordinates B 𝔤} [P.Presentation] {K : GKCoordinates B k} [K.Presentation]
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (γK : PairConjugation K) (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
  (ResK : Representations.{u} P ⥤ Representations.{u} K) [ResK.Additive] [ResK.PreservesHomology]

variable {Q M : Type*} [Category* Q] [Preadditive Q] [Category* M] [Preadditive M]
  (ResM : Q ⥤ M) (BP : Q ⥤ Representations.{u} P) (BK : M ⥤ Representations.{u} K)
  (ΓP : Q ⥤ Representations.{u} P) (ΓK : M ⥤ Representations.{u} K)
  (HQ : Qᵒᵖ ⥤ Q) (HM : Mᵒᵖ ⥤ M)
  [ResM.Additive] [BP.Additive] [BK.Additive] [ΓP.Additive] [ΓK.Additive]
  [HQ.Additive] [HM.Additive]

local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HK" => restrictedHermitianDualFunctor γK hC hK
local notation "up" => ComplexShape.up ℕ
local notation "down" => ComplexShape.down ℕ
local notation "ResKc" => Functor.mapHomologicalComplex (ResK) (up)
local notation "ZKc" => Functor.mapHomologicalComplex (ΓK) (up)
local notation "HKc" => Functor.mapHomologicalComplex (HK) (up)
local notation "UC" => restrictedHermitianDual_homologyIso (γP) hC (hP) l hl h₁
local notation "UK" => restrictedHermitianDual_homologyIso (γK) hC (hK) l hl h₁
local notation "Hmap" => HomologicalComplex.homologyMap

open ClassicalFPP.HomologyComparison

set_option maxHeartbeats 540000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two consecutive homology maps on the right-derived side may be
separated at the change of coefficient. On the left-derived side the exact
comparison and the change of functor give a single isomorphism. -/
theorem DualRestrictionOnHomology.project
    (eP : (HP) ⋙ ResK ≅ ResK.op ⋙ (HK)) (eQ : HQ ⋙ ResM ≅ ResM.op ⋙ HM)
    (eB : BP ⋙ ResK ≅ ResM ⋙ BK) (eZ : ΓP ⋙ ResK ≅ ResM ⋙ ΓK)
    (δP : BP.op ⋙ (HP) ≅ HQ ⋙ ΓP) (δK : BK.op ⋙ (HK) ≅ HM ⋙ ΓK)
    (J : ChainComplex Q ℕ) (n : ℕ)
    (h : DualRestrictionOnHomology
      γP hC hP l hl h₁ γK hK ResK ResM BP BK ΓP ΓK HQ HM eP eQ eB eZ δP δK J n) :
    let J₀ : ChainComplex M ℕ :=
      ((ResM).mapHomologicalComplex (down)).obj J
    let U : ChainComplex (Representations.{u} P) ℕ :=
      ((BP).mapHomologicalComplex (down)).obj J
    let U₀ : ChainComplex (Representations.{u} K) ℕ :=
      ((BK).mapHomologicalComplex (down)).obj J₀
    let V : CochainComplex Q ℕ :=
      ((HQ).mapHomologicalComplex (up)).obj J.op
    let V₀ : CochainComplex M ℕ :=
      ((HM).mapHomologicalComplex (up)).obj J₀.op
    let W : CochainComplex (Representations.{u} P) ℕ :=
      ((ΓP).mapHomologicalComplex (up)).obj V
    let g : ((HP).mapHomologicalComplex (up)).obj U.op ⟶ W :=
      HomologyComparison.dualComparisonOnComplex (BP) (ΓP) (HP) (HQ) (δP) J
    let g₀ : (HKc).obj U₀.op ⟶ (ZKc).obj V₀ :=
      HomologyComparison.dualComparisonOnComplex (BK) (ΓK) (HK) (HM) (δK) J₀
    let b : ((ResK).mapHomologicalComplex (down)).obj U ≅ U₀ :=
      (Functor.mapHomologicalComplexCompIso (eB) (down)).app J
    let z : (ResKc).obj W ⟶
        (ZKc).obj (((ResM).mapHomologicalComplex (up)).obj V) :=
      (Functor.mapHomologicalComplexCompIso (eZ) (up)).hom.app V
    let q := (ZKc).map (dualRestrictionOnComplex ResM ResM HM HQ eQ J)
    let a := ((U.sc n).mapHomologyIso ResK).symm ≪≫ HomologicalComplex.homologyMapIso b n
    ResK.map ((UC U n).hom ≫ Hmap g n) ≫ ((W.sc n).mapHomologyIso ResK).inv ≫
      Hmap z n ≫ Hmap q n =
        eP.hom.app (op (U.homology n)) ≫ (HK).map a.inv.op ≫ ((UK U₀ n).hom ≫ Hmap g₀ n) := by
  intro J₀ U U₀ V V₀ W g g₀ b z q a
  exact restrict_homology_comp (HK) (ResK.map ((UC U n).hom ≫ Hmap g n))
    ((W.sc n).mapHomologyIso ResK).inv (Hmap (z ≫ q) n) (Hmap z n) (Hmap q n)
    (eP.hom.app (op (U.homology n))) ((U.sc n).mapHomologyIso ResK).symm
    (HomologicalComplex.homologyMapIso b n) (UK U₀ n).hom (Hmap g₀ n)
    (HomologicalComplex.homologyMap_comp z q n) h

end ClassicalFPP.Representations
