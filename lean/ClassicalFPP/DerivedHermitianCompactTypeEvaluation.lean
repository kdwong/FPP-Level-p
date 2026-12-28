import ClassicalFPP.DerivedHermitianFormEvaluation
import ClassicalFPP.CompactFullProjectivity
import ClassicalFPP.CompactFiniteTypeCuts

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor
  hermitianInductionComparison completedRestrictionDualIso derivedHermitianComparisonNatIso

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

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The induced pairing admits equivariant cycle and cocycle representatives
for whole compact modules, with their actual prescribed homology classes. -/
theorem exists_bernsteinDerivedFormMap_compactHom_evaluation
    (hfull : Function.Surjective P.inclusion) (U V : Representations.{u} P)
    (e : (DInd) n ≅ (RΓ) n) (b : X ⟶ (L).obj (op X))
    (f : U ⟶ ((DInd) n).obj X) (g : V ⟶ ((DInd) n).obj X) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∃ (β : U ⟶ (T).cycles n) (ζ : V ⟶ (J).cycles n),
      β ≫ (T).homologyπ n = f ≫ e.hom.app X ≫ ((RΓ) n).map b ≫ (res).hom ∧
      ζ ≫ (J).homologyπ n = g ≫ (a).hom ∧
      ∀ (v : U.V) (w : V.V),
        restrictedHermitianFunctorEvaluation (((DInd) n).obj X) γP hC hP
            (linearMap ((formMap) e (δ) b) (linearMap f v)) (linearMap g w) =
          restrictedHermitianFunctorEvaluation ((J).X n) γP hC hP
            (linearMap ((Jh).iCycles n)
              (linearMap (HomologicalComplex.cyclesMap (E).inv n) (linearMap β v)))
            (linearMap ((J).iCycles n) (linearMap ζ w)) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  letI : Projective U := projective_of_full_compact_of_integral hfull hC lC hlC h₁C U
  letI : Projective V := projective_of_full_compact_of_integral hfull hC lC hlC h₁C V
  let q := f ≫ e.hom.app X ≫ ((RΓ) n).map b ≫ (res).hom
  let β := Projective.factorThru q ((T).homologyπ n)
  let ζ := Projective.factorThru (g ≫ (a).hom) ((J).homologyπ n)
  have hβ := Projective.factorThru_comp q ((T).homologyπ n)
  have hζ := Projective.factorThru_comp (g ≫ (a).hom) ((J).homologyπ n)
  refine ⟨β, ζ, hβ, hζ, ?_⟩
  have hd : (formMap) e (δ) b ≫ (δ).hom.app (op X) = e.hom.app X ≫ ((RΓ) n).map b := by
    change (e.hom.app X ≫ ((RΓ) n).map b ≫ ((δ).app (op X)).inv) ≫
      ((δ).app (op X)).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  intro v w
  have hc : linearMap ((T).homologyπ n) (linearMap β v) =
      linearMap (res).hom (linearMap ((δ).hom.app (op X))
        (linearMap ((formMap) e (δ) b) (linearMap f v))) := by
    have h := LinearMap.congr_fun (congrArg linearMap hβ) v
    have hd' := LinearMap.congr_fun (congrArg linearMap hd) (linearMap f v)
    exact h.trans (congrArg (linearMap (res).hom) hd'.symm)
  have hz : linearMap (a).inv (linearMap ((J).homologyπ n) (linearMap ζ w)) = linearMap g w := by
    have h := LinearMap.congr_fun (congrArg linearMap hζ) w
    have hi := LinearMap.congr_fun (congrArg linearMap (a).hom_inv_id) (linearMap g w)
    exact (congrArg (linearMap (a).inv) h).trans hi
  have he := derivedHermitianComparisonNatIso_evaluation D hD hDfin S hS hSfin r hP hQ
    γP hC γQ hB lC hlC h₁C lB hlB h₁B η X R n
    (linearMap ((formMap) e (δ) b) (linearMap f v)) (linearMap β v) hc (linearMap ζ w)
  rw [hz] at he
  exact he.symm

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
/-- A single equivariant cocycle representative and one finite threshold
compute all matrix coefficients on a finite-dimensional compact module. -/
theorem exists_bernsteinDerivedFormMap_compactType_eventually
    (hfull : Function.Surjective P.inclusion) (U : Representations.{u} P) [FiniteDimensional ℂ U.V]
    (e : (DInd) n ≅ (RΓ) n) (b : X ⟶ (L).obj (op X)) (f : U ⟶ ((DInd) n).obj X) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∃ β : U ⟶ (T).cycles n,
      β ≫ (T).homologyπ n = f ≫ e.hom.app X ≫ ((RΓ) n).map b ≫ (res).hom ∧
      ∃ s₀ : Finset ι, ∀ s, s₀ ⊆ s → ∀ (u : U.V) (z : ((J).cycles n).V) (v : (R.complex.X n).V),
        linearMap ((J).iCycles n) z =
          bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
            (compactInclusion D hD hDfin P hP (localUnit D hD s)) v →
        restrictedHermitianFunctorEvaluation (((DInd) n).obj X) γP hC hP
            (linearMap ((formMap) e (δ₀) b) (linearMap f u))
            (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
          restrictedHermitianFunctorEvaluation (R.complex.X n) γQ hB hQ
            (linearMap ((adj).counit.app ((L).obj (op (R.complex.X n))))
              (linearMap ((T).iCycles n) (linearMap β u))) v := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  obtain ⟨β, _, hβ, _, _⟩ := exists_bernsteinDerivedFormMap_compactHom_evaluation D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B (η₀) X R n hfull U U e b f f
  let Y := (H).obj (op ((Ind).obj (R.complex.X n)))
  let ξ : U.V →ₗ[ℂ] Y.V := (linearMap ((η₀).inv.app (op (R.complex.X n)))).comp
    ((linearMap ((T).iCycles n)).comp (linearMap β))
  obtain ⟨s₀, hs₀⟩ := inverseCut_eventually_id_on_finiteType D hD (conjugateModule Y γP hC).coaction
    ((ConjugateSpace.of Y.V).toLinearMap.comp ξ)
  refine ⟨β, hβ, s₀, ?_⟩
  have hd : (formMap) e (δ₀) b ≫ (δ₀).hom.app (op X) = e.hom.app X ≫ ((RΓ) n).map b := by
    change (e.hom.app X ≫ ((RΓ) n).map b ≫ ((δ₀).app (op X)).inv) ≫
      ((δ₀).app (op X)).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  intro s hs u z v hz
  have hc : linearMap ((T).homologyπ n) (linearMap β u) =
      linearMap (res).hom (linearMap ((δ₀).hom.app (op X))
        (linearMap ((formMap) e (δ₀) b) (linearMap f u))) := by
    have h := LinearMap.congr_fun (congrArg linearMap hβ) u
    have hd' := LinearMap.congr_fun (congrArg linearMap hd) (linearMap f u)
    exact h.trans (congrArg (linearMap (res).hom) hd'.symm)
  exact derivedHermitianComparison_compactGenerator_evaluation D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B X R n hLie hCoord
    (linearMap ((formMap) e (δ₀) b) (linearMap f u)) (linearMap β u) hc z s v hz (hs₀ s hs u)

end CompactGenerators

end ClassicalFPP.PairHecke
