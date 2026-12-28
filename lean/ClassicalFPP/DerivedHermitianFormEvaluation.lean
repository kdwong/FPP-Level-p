import ClassicalFPP.DerivedHermitianEvaluation

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor
  hermitianInductionComparison completedRestrictionDualIso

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
  [EnoughProjectives (Representations.{u} Q)]
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (lC : WithConv (C →ₗ[ℂ] ℂ)) (hlC : IsLeftIntegral lC) (h₁C : lC (1 : C) = 1)
  (lB : WithConv (B →ₗ[ℂ] ℂ)) (hlB : IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "H" => restrictedHermitianDualFunctor γP hC hP
local notation "L" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap
local notation "formMap" => bernsteinDerivedFormMap D hD hDfin S hS hSfin r hP hQ γP hC γQ hB

variable (η : (bernsteinFunctor D hD hDfin S hS hSfin r hP hQ).op ⋙
    restrictedHermitianDualFunctor γP hC hP ≅
      restrictedHermitianDualFunctor γQ hB hQ ⋙
        zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap)
  (X : Representations.{u} Q) (R : ProjectiveResolution X) (n : ℕ)

local notation "J" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ)) R.complex
local notation "Jh" => Functor.obj (Functor.mapHomologicalComplex (H) (ComplexShape.up ℕ)) (HomologicalComplex.op (J))
local notation "I" => restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X R
local notation "T" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ)) (InjectiveResolution.cocomplex (I))
local notation "E" => Iso.app (NatIso.mapHomologicalComplex η (ComplexShape.up ℕ)) R.complex.op
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B η n
local notation "a" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X R n
local notation "res" => InjectiveResolution.isoRightDerivedObj (I) (Γ) n

private theorem formMap_comp_duality (e : (DInd) n ≅ (RΓ) n) (b : X ⟶ (L).obj (op X)) :
    (formMap) e (δ) b ≫ (δ).hom.app (op X) = e.hom.app X ≫ ((RΓ) n).map b := by
  change (e.hom.app X ≫ ((RΓ) n).map b ≫ ((δ).app (op X)).inv) ≫
    ((δ).app (op X)).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every matrix coefficient of the actual induced pairing has a cocycle
representative with the prescribed derived coefficient-form class. -/
theorem exists_bernsteinDerivedFormMap_cocycle
    (e : (DInd) n ≅ (RΓ) n) (b : X ⟶ (L).obj (op X)) (x : (((DInd) n).obj X).V) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∃ β : ((T).cycles n).V,
      linearMap ((T).homologyπ n) β =
        linearMap (res).hom (linearMap (((RΓ) n).map b) (linearMap (e.hom.app X) x)) ∧
      ∀ z : ((J).cycles n).V,
        restrictedHermitianFunctorEvaluation (((DInd) n).obj X) γP hC hP
            (linearMap ((formMap) e (δ) b) x) (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
          restrictedHermitianFunctorEvaluation ((J).X n) γP hC hP
            (linearMap ((Jh).iCycles n) (linearMap (HomologicalComplex.cyclesMap (E).inv n) β))
            (linearMap ((J).iCycles n) z) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  obtain ⟨β, hβ⟩ := surjective_of_epi ((T).homologyπ n)
    (linearMap (res).hom (linearMap (((RΓ) n).map b) (linearMap (e.hom.app X) x)))
  refine ⟨β, hβ, ?_⟩
  have hx : linearMap ((δ).hom.app (op X)) (linearMap ((formMap) e (δ) b) x) =
      linearMap (((RΓ) n).map b) (linearMap (e.hom.app X) x) := by
    exact congrArg (fun f ↦ linearMap f x)
      (formMap_comp_duality D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
        lC hlC h₁C lB hlB h₁B η X n e b)
  have hβ' := hβ.trans (congrArg (linearMap (res).hom) hx.symm)
  intro z
  exact (derivedHermitianComparisonNatIso_evaluation D hD hDfin S hS hSfin r hP hQ
    γP hC γQ hB lC hlC h₁C lB hlB h₁B η X R n
    (linearMap ((formMap) e (δ) b) x) β hβ' z).symm

section CompactGenerators

set_option allowUnsafeReducibility true in
attribute [local semireducible] bernsteinFunctor

variable (hLie : ∀ y, γP.lie y = γQ.lie y)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))

local notation "η₀" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)
local notation "δ₀" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η₀) n
local notation "adj" => restrictCompactZuckermanAdjunction r hP

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual induced pairing is computed by the coefficient counit on
cocycle representatives and every sufficiently large compact generator. -/
theorem exists_bernsteinDerivedFormMap_compactGenerator_evaluation
    (e : (DInd) n ≅ (RΓ) n) (b : X ⟶ (L).obj (op X)) (x : (((DInd) n).obj X).V) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∃ β : ((T).cycles n).V,
      linearMap ((T).homologyπ n) β =
        linearMap (res).hom (linearMap (((RΓ) n).map b) (linearMap (e.hom.app X) x)) ∧
      ∃ s₀ : Finset ι, ∀ s, s₀ ⊆ s → ∀ (z : ((J).cycles n).V) (v : (R.complex.X n).V),
        linearMap ((J).iCycles n) z =
          bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
            (compactInclusion D hD hDfin P hP (localUnit D hD s)) v →
        restrictedHermitianFunctorEvaluation (((DInd) n).obj X) γP hC hP
            (linearMap ((formMap) e (δ₀) b) x) (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
          restrictedHermitianFunctorEvaluation (R.complex.X n) γQ hB hQ
            (linearMap ((adj).counit.app ((L).obj (op (R.complex.X n))))
              (linearMap ((T).iCycles n) β)) v := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  obtain ⟨β, hβ, _⟩ := exists_bernsteinDerivedFormMap_cocycle D hD hDfin S hS hSfin r hP hQ
    γP hC γQ hB lC hlC h₁C lB hlB h₁B (η₀) X R n e b x
  have hx : linearMap ((δ₀).hom.app (op X)) (linearMap ((formMap) e (δ₀) b) x) =
      linearMap (((RΓ) n).map b) (linearMap (e.hom.app X) x) := by
    exact congrArg (fun f ↦ linearMap f x)
      (formMap_comp_duality D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
        lC hlC h₁C lB hlB h₁B (η₀) X n e b)
  have hβ' := hβ.trans (congrArg (linearMap (res).hom) hx.symm)
  obtain ⟨s₀, hs₀⟩ := derivedHermitianComparison_compactGenerator_eventually D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B X R n hLie hCoord
    (linearMap ((formMap) e (δ₀) b) x) β hβ'
  exact ⟨β, hβ, s₀, hs₀⟩

end CompactGenerators

end ClassicalFPP.PairHecke
