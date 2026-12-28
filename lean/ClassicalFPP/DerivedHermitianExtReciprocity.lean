import ClassicalFPP.DerivedHermitianFormEvaluation
import ClassicalFPP.HermitianExtTranspose
import ClassicalFPP.HermitianExtInverseCocycles
import ClassicalFPP.ZuckermanInverseCocycles

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor zuckermanFunctor
  restrictedHermitianDual_injectiveResolution hermitianExtTransposeEquiv
  derivedHermitianComparisonNatIso zuckermanDerivedHomIso injectiveHomologyIsoExt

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
  [EnoughProjectives (Representations.{u} Q)] [HasExt.{u} (Representations.{u} Q)]
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (lC : WithConv (C →ₗ[ℂ] ℂ)) (hlC : IsLeftIntegral lC) (h₁C : lC (1 : C) = 1)
  (lB : WithConv (B →ₗ[ℂ] ℂ)) (hlB : IsLeftIntegral lB) (h₁B : lB (1 : B) = 1)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap

variable (η : (bernsteinFunctor D hD hDfin S hS hSfin r hP hQ).op ⋙
    restrictedHermitianDualFunctor γP hC hP ≅
      restrictedHermitianDualFunctor γQ hB hQ ⋙
        zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap)
  (X : Representations.{u} Q) (R : ProjectiveResolution X) (n : ℕ)
  (U : Representations.{u} P) [Projective U]

local notation "Ur" => restrictCompact r U
local notation "I" => restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X R
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ n
local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B η n
local notation "q" => zuckermanDerivedHomIso hP hQ r U (Functor.obj (HQ) (op X)) (I) n
local notation "i" => injectiveHomologyIsoExt (R := ℂ) (I) (Ur) n
local notation "tr" => hermitianExtTransposeEquiv γQ hB hQ lB hlB h₁B X (Ur) R n
local notation "formMap" => bernsteinDerivedFormMap D hD hDfin S hS hSfin r hP hQ γP hC γQ hB

/-- Algebraic derived Hermitian reciprocity, with the actual dual resolution
and the existing ordinary Hom--Ext identifications. -/
def derivedHermitianExtHomEquiv :
    (U ⟶ (HP).obj (op ((DInd).obj X))) ≃+
      Abelian.Ext X ((HQ).obj (op (Ur))) n := by
  let c := ((linearCoyoneda ℂ _).obj (op U)).mapIso ((δ).app (op X))
  exact ((c ≪≫ (q) ≪≫ (i)).toLinearEquiv.toAddEquiv).trans (tr)

local notation "rec" => derivedHermitianExtHomEquiv D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B η X R n U

theorem derivedHermitianExtHomEquiv_apply (f : U ⟶ (HP).obj (op ((DInd).obj X))) :
    (rec) f = (tr) ((i).hom ((q).hom (f ≫ (δ).hom.app (op X)))) := rfl

/-- The canonical evaluation determined by the reciprocal ordinary Ext class. -/
def derivedHermitianExtEvaluation (ξ : Abelian.Ext X ((HQ).obj (op (Ur))) n)
    (u : U.V) (y : ((DInd).obj X).V) : ℂ :=
  restrictedHermitianFunctorEvaluation ((DInd).obj X) γP hC hP
    (linearMap ((rec).symm ξ) u) y

local notation "evExt" => derivedHermitianExtEvaluation D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B η X R n U

/-- Integer units act on actual inverse-reciprocity evaluation by the
same real unit. -/
theorem derivedHermitianExtEvaluation_zsmul_unit (c : ℤˣ)
    (ξ : Abelian.Ext X ((HQ).obj (op (Ur))) n) (u₀ : U.V) (y : ((DInd).obj X).V) :
    (evExt) (c • ξ) u₀ y = c • (evExt) ξ u₀ y := by
  let e : (U ⟶ (HP).obj (op ((DInd).obj X))) →+ ℂ :=
    { toFun := fun f ↦ restrictedHermitianFunctorEvaluation ((DInd).obj X) γP hC hP
        (linearMap f u₀) y
      map_zero' := by simp only [linearMap_zero, LinearMap.zero_apply, map_zero]
      map_add' := by
        intro f g
        simp only [linearMap_add, LinearMap.add_apply, map_add]
      }
  exact map_zsmul_unit (e.comp (rec).symm.toAddMonoidHom) c ξ

set_option backward.isDefEq.respectTransparency false in
/-- The reciprocal class of the actual induced form is its actual derived
coefficient-form class, followed by the ordinary Hermitian Ext transpose. -/
theorem derivedHermitianExtHomEquiv_formMap (e : (DInd) ≅ (RΓ))
    (b : X ⟶ (HQ).obj (op X)) (f : U ⟶ (DInd).obj X) :
    (rec) (f ≫ (formMap) e (δ) b) =
      (tr) ((i).hom ((q).hom (f ≫ e.hom.app X ≫ (RΓ).map b))) := by
  have hd : (formMap) e (δ) b ≫ (δ).hom.app (op X) = e.hom.app X ≫ (RΓ).map b := by
    change (e.hom.app X ≫ (RΓ).map b ≫ ((δ).app (op X)).inv) ≫ ((δ).app (op X)).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [derivedHermitianExtHomEquiv_apply]
  exact congrArg (fun k : U ⟶ (RΓ).obj ((HQ).obj (op X)) ↦ (tr) ((i).hom ((q).hom k)))
    (by simpa only [Category.assoc] using congrArg (fun k ↦ f ≫ k) hd)

set_option backward.isDefEq.respectTransparency false in
/-- The reciprocal ordinary Ext class determines every value of the actual
induced pairing, without a choice of cycle or a finite compact projection. -/
theorem derivedHermitianExtEvaluation_formMap (e : (DInd) ≅ (RΓ))
    (b : X ⟶ (HQ).obj (op X)) (f : U ⟶ (DInd).obj X) (u : U.V) (y : ((DInd).obj X).V) :
    (evExt) ((tr) ((i).hom ((q).hom (f ≫ e.hom.app X ≫ (RΓ).map b)))) u y =
      restrictedHermitianFunctorEvaluation ((DInd).obj X) γP hC hP
        (linearMap ((formMap) e (δ) b) (linearMap f u)) y := by
  rw [← derivedHermitianExtHomEquiv_formMap D hD hDfin S hS hSfin r hP hQ
    γP hC γQ hB lC hlC h₁C lB hlB h₁B η X R n U e b f]
  unfold derivedHermitianExtEvaluation
  rw [AddEquiv.symm_apply_apply]
  rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] restrictedHermitianDual_injectiveResolution

local notation "MR" => ChainComplex.linearYonedaObj R.complex ℂ (Functor.obj (HQ) (op (Ur)))
local notation "NI" => injectiveExtCochains (R := ℂ) (I) (Ur)
local notation "KΓ" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (InjectiveResolution.cocomplex (I))
local notation "ires" => InjectiveResolution.isoRightDerivedObj (I) (Γ) n
local notation "adj" => restrictCompactZuckermanAdjunction r hP

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The inverse reciprocity functional of a prescribed projective cocycle
has an actual Zuckerman cocycle representative whose counit is exactly
the ordinary Hermitian transpose of that prescribed cocycle. -/
theorem exists_derivedHermitianExtHomEquiv_inverse_cocycle (θ : (MR).cycles n) :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∃ β : U ⟶ (KΓ).cycles n,
      β ≫ (KΓ).homologyπ n =
        ((rec).symm ((projectiveHomologyIsoExt (R := ℂ) R ((HQ).obj (op (Ur))) n).hom
          ((MR).homologyπ n θ))) ≫ (δ).hom.app (op X) ≫ (ires).hom ∧
      (restrictCompactFunctor r).map (β ≫ (KΓ).iCycles n) ≫
          (adj).counit.app ((I).cocomplex.X n) =
        restrictedHermitianTranspose γQ hB hQ ((MR).iCycles n θ) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  let ξ := (projectiveHomologyIsoExt (R := ℂ) R ((HQ).obj (op (Ur))) n).hom
    ((MR).homologyπ n θ)
  let f := (rec).symm ξ
  obtain ⟨α, hα, ht⟩ := exists_hermitianExtTranspose_inverse_complex_cocycle
    γQ hB hQ lB hlB h₁B X (Ur) R n θ
  obtain ⟨β, hβ, hc⟩ := exists_zuckermanDerivedHomIso_inverse_cocycle
    r hP hQ U ((HQ).obj (op X)) (I) n α
  have hr : (tr) ((i).hom ((q).hom (f ≫ (δ).hom.app (op X)))) = ξ :=
    (derivedHermitianExtHomEquiv_apply D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
      lC hlC h₁C lB hlB h₁B η X R n U f).symm.trans ((rec).apply_symm_apply ξ)
  have hi : (i).hom ((q).hom (f ≫ (δ).hom.app (op X))) =
      (i).hom ((NI).homologyπ n α) := (tr).injective (hr.trans ht.symm)
  have hq : (q).hom (f ≫ (δ).hom.app (op X)) = (NI).homologyπ n α :=
    (ModuleCat.mono_iff_injective (i).hom).mp inferInstance hi
  have hf : f ≫ (δ).hom.app (op X) = (q).inv ((NI).homologyπ n α) :=
    (congrArg (fun g ↦ g (f ≫ (δ).hom.app (op X))) (q).hom_inv_id).symm.trans
      (congrArg (q).inv hq)
  refine ⟨β, ?_, hc.trans hα⟩
  exact hβ.trans ((congrArg (· ≫ (ires).hom) hf.symm).trans
    (Category.assoc f ((δ).hom.app (op X)) (ires).hom))

end ClassicalFPP.PairHecke
