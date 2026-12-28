import ClassicalFPP.HermitianRestrictionHomology
import ClassicalFPP.DualComplexComparison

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
local notation "O" => HomologicalComplex.opFunctor (Representations K) (down)
local notation "UC" => restrictedHermitianDual_homologyIso (γP) hC (hP) l hl h₁
local notation "UK" => restrictedHermitianDual_homologyIso (γK) hC (hK) l hl h₁
local notation "Hmap" => HomologicalComplex.homologyMap

set_option maxHeartbeats 550000 in
/-- Compatibility on homology, with the two changes of coefficient composed. -/
abbrev DualRestrictionOnHomology
    (eP : (HP) ⋙ ResK ≅ ResK.op ⋙ (HK)) (eQ : HQ ⋙ ResM ≅ ResM.op ⋙ HM)
    (eB : BP ⋙ ResK ≅ ResM ⋙ BK) (eZ : ΓP ⋙ ResK ≅ ResM ⋙ ΓK)
    (δP : BP.op ⋙ (HP) ≅ HQ ⋙ ΓP) (δK : BK.op ⋙ (HK) ≅ HM ⋙ ΓK)
    (J : ChainComplex Q ℕ) (n : ℕ) : Prop :=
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
    let q : (ResKc).obj (((ΓP).mapHomologicalComplex (up)).obj V) ⟶ (ZKc).obj V₀ := z ≫
      (ZKc).map (HomologyComparison.dualRestrictionOnComplex (ResM) (ResM) (HM) (HQ) (eQ) J)
    (ResK).map ((UC U n).hom ≫ Hmap g n) ≫ ((W.sc n).mapHomologyIso (ResK)).inv ≫ Hmap q n =
      (eP).hom.app (op (U.homology n)) ≫
        (HK).map (((U.sc n).mapHomologyIso (ResK)).hom).op ≫
        (HK).map (Hmap b.inv n).op ≫ (UK U₀ n).hom ≫ Hmap g₀ n

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the comparison of duality with two additive functors commutes with
restriction on complexes, it also commutes with restriction on homology. -/
theorem dualRestrictionOnHomology_of_complex
    (eP : (HP) ⋙ ResK ≅ ResK.op ⋙ (HK)) (eQ : HQ ⋙ ResM ≅ ResM.op ⋙ HM)
    (eB : BP ⋙ ResK ≅ ResM ⋙ BK) (eZ : ΓP ⋙ ResK ≅ ResM ⋙ ΓK)
    (δP : BP.op ⋙ (HP) ≅ HQ ⋙ ΓP) (δK : BK.op ⋙ (HK) ≅ HM ⋙ ΓK)
    (J : ChainComplex Q ℕ) (n : ℕ)
    (h :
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
      let p := HomologyComparison.dualRestrictionOnComplex ResK ResK (HK) (HP) eP U
      let f := (HKc).map ((O).map b.inv.op)
      let d := (ZKc).map (HomologyComparison.dualRestrictionOnComplex ResM ResM HM HQ eQ J)
      ((ResKc).map g ≫ z) ≫ d = (p ≫ f) ≫ g₀) :
    DualRestrictionOnHomology
      γP hC hP l hl h₁ γK hK ResK ResM BP BK ΓP ΓK HQ HM eP eQ eB eZ δP δK J n := by
  unfold DualRestrictionOnHomology
  intro J₀ U U₀ V V₀ W g g₀ b z q
  let p := HomologyComparison.dualRestrictionOnComplex (ResK) (ResK) (HK) (HP) (eP) U
  let f := (HKc).map ((O).map b.inv.op)
  let d := (ZKc).map (HomologyComparison.dualRestrictionOnComplex (ResM) (ResM) (HM) (HQ) (eQ) J)
  have hcoef : (ResKc).map g ≫ q = p ≫ f ≫ g₀ :=
    (Category.assoc ((ResKc).map g) z d).symm.trans (h.trans (Category.assoc p f g₀))
  exact homology_of_restricted_dual_square (γP) hC (hP) l hl h₁ (γK) (hK) (ResK)
    (eP) (U := U) (U₀ := U₀) (W := W) (W₀ := (ZKc).obj V₀) g g₀ b q n hcoef

end ClassicalFPP.Representations
