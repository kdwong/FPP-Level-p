import ClassicalFPP.PairHermitianHomologyEvaluation
import ClassicalFPP.DerivedHermitianNaturality
import ClassicalFPP.HermitianInductionCompactEvaluation

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped ComplexConjugate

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

local instance : (Ind).Additive := bernsteinFunctor_additive D hD hDfin S hS hSfin r hP hQ
local instance : (Ind).PreservesZeroMorphisms := by infer_instance

variable (η : (bernsteinFunctor D hD hDfin S hS hSfin r hP hQ).op ⋙
    restrictedHermitianDualFunctor γP hC hP ≅
      restrictedHermitianDualFunctor γQ hB hQ ⋙
        zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap)
  (X : Representations.{u} Q)
  (R : ProjectiveResolution X) (n : ℕ)

local notation "J" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ)) R.complex
local notation "Jh" => Functor.obj (Functor.mapHomologicalComplex (H) (ComplexShape.up ℕ)) (HomologicalComplex.op (J))
local notation "I" => restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X R
local notation "T" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ)) (InjectiveResolution.cocomplex (I))
local notation "E" => Iso.app (NatIso.mapHomologicalComplex η (ComplexShape.up ℕ)) R.complex.op
local notation "U" => bernsteinDerivedHermitianDualIsoCohomology D hD hDfin S hS hSfin
  r hP hQ γP hC lC hlC h₁C X R n
private def dualResolutionDerivedIso :
    (zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n).obj ((L).obj (op X)) ≅
      (T).homology n := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  exact InjectiveResolution.isoRightDerivedObj (I) (Γ) n

local notation "b" => dualResolutionDerivedIso r hP hQ γQ hB lB hlB h₁B X R n
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B η n
local notation "a" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X R n

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual natural derived Hermitian comparison is evaluated by the inverse
termwise comparison on cocycle representatives, on every projective resolution. -/
theorem derivedHermitianComparisonNatIso_evaluation
    (f : ((H).obj (op (((DInd) n).obj X))).V) (β : ((T).cycles n).V)
    (hβ : linearMap ((T).homologyπ n) β = linearMap (b).hom (linearMap ((δ).hom.app (op X)) f))
    (z : ((J).cycles n).V) :
    restrictedHermitianFunctorEvaluation ((J).X n) γP hC hP
        (linearMap ((Jh).iCycles n) (linearMap (HomologicalComplex.cyclesMap (E).inv n) β))
        (linearMap ((J).iCycles n) z) =
      restrictedHermitianFunctorEvaluation (((DInd) n).obj X) γP hC hP f
        (linearMap (a).inv (linearMap ((J).homologyπ n) z)) := by
  let α := linearMap (HomologicalComplex.cyclesMap (E).inv n) β
  let EH := HomologicalComplex.homologyMapIso (E) n
  have hπ : linearMap ((Jh).homologyπ n) α =
      linearMap EH.inv (linearMap ((T).homologyπ n) β) := by
    have he := congrArg linearMap (HomologicalComplex.homologyπ_naturality (E).inv n)
    convert (LinearMap.congr_fun he β).symm using 1 <;> rfl
  have hδ := derivedHermitianComparisonNatIso_hom_app_resolution D hD hDfin S hS hSfin r hP hQ
    γP hC γQ hB lC hlC h₁C lB hlB h₁B η X R n
  have hc : (δ).hom.app (op X) ≫ (b).hom ≫ EH.inv = (U).hom := by
    apply (congrArg (fun t ↦ t ≫ (b).hom ≫ EH.inv) hδ).trans
    change ((U).hom ≫ EH.hom ≫ (b).inv) ≫ (b).hom ≫ EH.inv = (U).hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hf : linearMap EH.inv (linearMap (b).hom (linearMap ((δ).hom.app (op X)) f)) =
      linearMap (U).hom f := by
    exact congrArg (fun t ↦ linearMap t f) hc
  have hα := hπ.trans ((congrArg (linearMap EH.inv) hβ).trans hf)
  exact bernsteinDerivedHermitianDualIsoCohomology_evaluation D hD hDfin S hS hSfin
    r hP hQ γP hC lC hlC h₁C X R n f α hα z

section CompactGenerators

set_option allowUnsafeReducibility true in
attribute [local semireducible] bernsteinFunctor

variable (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))

local notation "η₀" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)
local notation "E₀" => Iso.app (NatIso.mapHomologicalComplex (η₀) (ComplexShape.up ℕ)) R.complex.op
local notation "δ₀" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η₀) n
local notation "adj" => restrictCompactZuckermanAdjunction r hP

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a compact inducing generator, the actual derived Hermitian comparison
evaluates by the Zuckerman counit on a cocycle representative. -/
theorem derivedHermitianComparison_compactGenerator_evaluation
    (f : ((H).obj (op (((DInd) n).obj X))).V) (β : ((T).cycles n).V)
    (hβ : linearMap ((T).homologyπ n) β =
      linearMap (b).hom (linearMap ((δ₀).hom.app (op X)) f))
    (z : ((J).cycles n).V) (s : Finset ι) (x : (R.complex.X n).V)
    (hz : linearMap ((J).iCycles n) z =
      bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
        (compactInclusion D hD hDfin P hP (localUnit D hD s)) x)
    (hcut : let Y := (H).obj (op ((Ind).obj (R.complex.X n)))
      let ξ := linearMap ((η₀).inv.app (op (R.complex.X n))) (linearMap ((T).iCycles n) β)
      inverseCut D hD (conjugateModule Y γP hC).coaction s (ConjugateSpace.of Y.V ξ) =
        ConjugateSpace.of Y.V ξ) :
    restrictedHermitianFunctorEvaluation (((DInd) n).obj X) γP hC hP f
        (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
      restrictedHermitianFunctorEvaluation (R.complex.X n) γQ hB hQ
        (linearMap ((adj).counit.app ((L).obj (op (R.complex.X n))))
          (linearMap ((T).iCycles n) β)) x := by
  let Y := (H).obj (op ((Ind).obj (R.complex.X n)))
  let βn := linearMap ((T).iCycles n) β
  let ξ := linearMap ((η₀).inv.app (op (R.complex.X n))) βn
  let g := ((adj).homEquiv Y ((L).obj (op (R.complex.X n)))).symm
    ((η₀).hom.app (op (R.complex.X n)))
  have hi : linearMap ((Jh).iCycles n)
      (linearMap (HomologicalComplex.cyclesMap (E₀).inv n) β) = ξ := by
    have he := congrArg linearMap (HomologicalComplex.cyclesMap_i (E₀).inv n)
    convert LinearMap.congr_fun he β using 1 <;> rfl
  have hm := derivedHermitianComparisonNatIso_evaluation D hD hDfin S hS hSfin r hP hQ
    γP hC γQ hB lC hlC h₁C lB hlB h₁B (η₀) X R n f β hβ z
  have hm' := (congrArg₂ (fun t v ↦ restrictedHermitianFunctorEvaluation ((J).X n) γP hC hP t v)
    hi hz).symm.trans hm
  have hd := hermitianInductionComparison_compactEvaluation_of_fixedCut D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB hLie hCoord (R.complex.X n) ξ x s hcut
  change restrictedHermitianFunctorEvaluation (R.complex.X n) γQ hB hQ (linearMap g ξ) x =
    restrictedHermitianFunctorEvaluation ((Ind).obj (R.complex.X n)) γP hC hP ξ
      (bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
        (compactInclusion D hD hDfin P hP (localUnit D hD s)) x) at hd
  have hη : linearMap ((η₀).hom.app (op (R.complex.X n))) ξ = βn := by
    have he := congrArg (fun t ↦ linearMap t βn) ((η₀).inv_hom_id_app (op (R.complex.X n)))
    convert he using 1 <;> rfl
  have hg : linearMap g ξ =
      linearMap ((adj).counit.app ((L).obj (op (R.complex.X n)))) βn := by
    dsimp only [g]
    rw [Adjunction.homEquiv_counit, linearMap_comp, LinearMap.comp_apply]
    exact congrArg (linearMap ((adj).counit.app ((L).obj (op (R.complex.X n))))) hη
  exact hm'.symm.trans (hd.symm.trans
    (congrArg (fun t ↦ restrictedHermitianFunctorEvaluation (R.complex.X n) γQ hB hQ t x) hg))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every cocycle functional admits sufficiently large finite cuts for which
the compact-generator formula holds; no fixed-cut hypothesis is imposed. -/
theorem derivedHermitianComparison_compactGenerator_eventually
    (f : ((H).obj (op (((DInd) n).obj X))).V) (β : ((T).cycles n).V)
    (hβ : linearMap ((T).homologyπ n) β =
      linearMap (b).hom (linearMap ((δ₀).hom.app (op X)) f)) :
    ∃ s₀ : Finset ι, ∀ s, s₀ ⊆ s → ∀ (z : ((J).cycles n).V) (x : (R.complex.X n).V),
      linearMap ((J).iCycles n) z =
        bernsteinTmul D hD hDfin S hS hSfin r hP hQ (R.complex.X n)
          (compactInclusion D hD hDfin P hP (localUnit D hD s)) x →
      restrictedHermitianFunctorEvaluation (((DInd) n).obj X) γP hC hP f
          (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
        restrictedHermitianFunctorEvaluation (R.complex.X n) γQ hB hQ
          (linearMap ((adj).counit.app ((L).obj (op (R.complex.X n))))
            (linearMap ((T).iCycles n) β)) x := by
  let Y := (H).obj (op ((Ind).obj (R.complex.X n)))
  let ξ := linearMap ((η₀).inv.app (op (R.complex.X n))) (linearMap ((T).iCycles n) β)
  obtain ⟨s₀, hs₀⟩ := inverseCut_eventually_id D hD (conjugateModule Y γP hC).coaction
    (ConjugateSpace.of Y.V ξ)
  refine ⟨s₀, ?_⟩
  intro s hs z x hz
  exact derivedHermitianComparison_compactGenerator_evaluation D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B X R n hLie hCoord f β hβ z s x hz (hs₀ s hs)

end CompactGenerators

end ClassicalFPP.PairHecke
