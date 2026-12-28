import ClassicalFPP.HermitianDualComplexNaturality

/-! Natural comparison on homology of a square involving restricted duals. -/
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
  (R : Representations.{u} P ⥤ Representations.{u} K) [R.Additive] [R.PreservesHomology]

local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HK" => restrictedHermitianDualFunctor γK hC hK
local notation "Rup" => Functor.mapHomologicalComplex R (ComplexShape.up ℕ)
local notation "HKc" => Functor.mapHomologicalComplex (HK) (ComplexShape.up ℕ)
local notation "O" => HomologicalComplex.opFunctor (Representations K) (ComplexShape.down ℕ)
local notation "UC" => restrictedHermitianDual_homologyIso γP hC hP l hl h₁
local notation "UK" => restrictedHermitianDual_homologyIso γK hC hK l hl h₁
local notation "Hmap" => HomologicalComplex.homologyMap

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Suppose the exact functor R commutes with the Hermitian dual by e.
A commutative square from the dual of U to W, with change of source b and
change of target q, then gives the same square on homology in every degree. -/
theorem homology_of_restricted_dual_square (e : (HP) ⋙ R ≅ R.op ⋙ (HK))
    {U : ChainComplex (Representations.{u} P) ℕ}
    {U₀ : ChainComplex (Representations.{u} K) ℕ}
    {W : CochainComplex (Representations.{u} P) ℕ}
    {W₀ : CochainComplex (Representations.{u} K) ℕ}
    (g : ((HP).mapHomologicalComplex (.up ℕ)).obj U.op ⟶ W)
    (g₀ : (HKc).obj U₀.op ⟶ W₀)
    (b : (R.mapHomologicalComplex (.down ℕ)).obj U ≅ U₀)
    (q : (Rup).obj W ⟶ W₀) (n : ℕ) :
    let p := (Functor.mapHomologicalComplexCompIso e (.up ℕ)).hom.app U.op
    let f := (HKc).map ((O).map b.inv.op)
    (Rup).map g ≫ q = p ≫ f ≫ g₀ →
      R.map ((UC U n).hom ≫ Hmap g n) ≫ ((W.sc n).mapHomologyIso R).inv ≫ Hmap q n =
        e.hom.app (op (U.homology n)) ≫
          (HK).map (((U.sc n).mapHomologyIso R).hom).op ≫
          (HK).map (Hmap b.inv n).op ≫ (UK U₀ n).hom ≫ Hmap g₀ n := by
  intro p f hcoef
  let U' := (R.mapHomologicalComplex (.down ℕ)).obj U
  let C := ((HP).mapHomologicalComplex (.up ℕ)).obj U.op
  have hg : R.map (Hmap g n) ≫ ((W.sc n).mapHomologyIso R).inv =
      ((C.sc n).mapHomologyIso R).inv ≫ Hmap ((Rup).map g) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map g) R
  have hH : Hmap ((Rup).map g) n ≫ Hmap q n =
      Hmap p n ≫ Hmap f n ≫ Hmap g₀ n :=
    (HomologicalComplex.homologyMap_comp ((Rup).map g) q n).symm.trans
      ((congrArg (fun a ↦ Hmap a n) hcoef).trans
        ((HomologicalComplex.homologyMap_comp p (f ≫ g₀) n).trans
          (congrArg (Hmap p n ≫ ·) (HomologicalComplex.homologyMap_comp f g₀ n))))
  have hres : R.map (UC U n).hom ≫ ((C.sc n).mapHomologyIso R).inv ≫ Hmap p n =
      e.hom.app (op (U.homology n)) ≫
        (HK).map (((U.sc n).mapHomologyIso R).hom).op ≫ (UK U' n).hom :=
    restrictedHermitianDual_homologyIso_restriction (γP) hC (hP) l hl h₁
      (γK) (hK) R e U n
  have hdual : (UK U' n).hom ≫ Hmap f n = (HK).map (Hmap b.inv n).op ≫ (UK U₀ n).hom :=
    (restrictedHermitianDual_homologyIso_naturality (γK) hC (hK) l hl h₁ b.inv n).symm
  have h := HomologyComparison.homology_restriction_paste
    (R.map (UC U n).hom) (R.map (Hmap g n))
    ((W.sc n).mapHomologyIso R).inv ((C.sc n).mapHomologyIso R).inv
    (Hmap q n) (Hmap ((Rup).map g) n) (Hmap p n) (Hmap f n) (Hmap g₀ n)
    (e.hom.app (op (U.homology n)))
    ((HK).map (((U.sc n).mapHomologyIso R).hom).op)
    (UK U' n).hom ((HK).map (Hmap b.inv n).op) (UK U₀ n).hom hg hH hres hdual
  have hmap := congrArg (fun a ↦ a ≫ ((W.sc n).mapHomologyIso R).inv ≫ Hmap q n)
    (R.map_comp (UC U n).hom (Hmap g n))
  exact hmap.trans ((Category.assoc _ _ _).trans h)

end ClassicalFPP.Representations
