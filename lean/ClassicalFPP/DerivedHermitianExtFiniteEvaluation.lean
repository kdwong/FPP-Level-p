import ClassicalFPP.DerivedHermitianExtReciprocity
import ClassicalFPP.BernsteinFiniteHermitianEvaluation
import ClassicalFPP.BernsteinCompactCounitEvaluation
import ClassicalFPP.DerivedHermitianEvaluation
import ClassicalFPP.ProjectiveExtZero
import ClassicalFPP.HermitianInductionCompactEvaluation
import ClassicalFPP.BernsteinCompactGeneration
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped ComplexConjugate BigOperators TensorProduct

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] zuckermanFunctor
  derivedHermitianExtHomEquiv derivedHermitianComparisonNatIso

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
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
  (X : Representations.{u} Q) (R : ProjectiveResolution X) (n : ℕ)
  (U : Representations.{u} P) [Projective U] [FiniteDimensional ℂ U.V]

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ n
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Ur" => restrictCompact r U
local notation "I" => restrictedHermitianDual_injectiveResolution γQ hB hQ lB hlB h₁B X R
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "KΓ" => Functor.obj (Functor.mapHomologicalComplex (Γ) (ComplexShape.up ℕ))
  (InjectiveResolution.cocomplex (I))
local notation "J" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ)) R.complex
local notation "MR" => ChainComplex.linearYonedaObj R.complex ℂ (Functor.obj (HQ) (op (Ur)))
local notation "η" => hermitianInductionComparison r hP hQ γP hC γQ hB hLie hCoord
  (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ)
  (completedRestrictionDualIso D hD hDfin S hS hSfin r hP hQ hC hB)
local notation "δ" => derivedHermitianComparisonNatIso D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) n
local notation "rec" => derivedHermitianExtHomEquiv D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) X R n U
local notation "evExt" => derivedHermitianExtEvaluation D hD hDfin S hS hSfin r hP hQ
  γP hC γQ hB lC hlC h₁C lB hlB h₁B (η) X R n U
local notation "a" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X R n
local notation "ires" => InjectiveResolution.isoRightDerivedObj (I) (Γ) n
local notation "adj" => restrictCompactZuckermanAdjunction r hP

local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "JH" => Functor.obj (Functor.mapHomologicalComplex (HP) (ComplexShape.up ℕ))
  (HomologicalComplex.op (J))
local notation "Eco" => Iso.app (NatIso.mapHomologicalComplex (η) (ComplexShape.up ℕ)) R.complex.op
local instance inverseExtFiniteTarget : FiniteDimensional ℂ ((HP).obj (op U)).V :=
  restrictedHermitianDual_finiteDimensional γP hC hP U

/-- The actual Hermitian transpose of an inverse Ext cocycle representative. -/
def inverseHermitianExtCocycleTest (β : U ⟶ (KΓ).cycles n) :
    (J).X n ⟶ (HP).obj (op U) :=
  restrictedHermitianTranspose γP hC hP
    ((β ≫ (KΓ).iCycles n) ≫ (η).inv.app (op (R.complex.X n)))

/-- Its original ordinary finite-target Bernstein reciprocity coefficient. -/
def inverseHermitianExtCocycleCoefficient (β : U ⟶ (KΓ).cycles n) :
    R.complex.X n ⟶ restrictCompact r ((HP).obj (op U)) :=
  bernsteinFiniteHomEquiv D hD hDfin S hS hSfin r hP hQ ((HP).obj (op U))
    (R.complex.X n)
    (inverseHermitianExtCocycleTest D hD hDfin S hS hSfin r hP hQ γP hC γQ hB
      lB hlB h₁B hLie hCoord X R n U β)

local notation "test" β => inverseHermitianExtCocycleTest
  D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lB hlB h₁B hLie hCoord X R n U β
local notation "coeff" β => inverseHermitianExtCocycleCoefficient
  D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lB hlB h₁B hLie hCoord X R n U β
local notation "χ" θ => Iso.hom (projectiveHomologyIsoExt (R := ℂ) R
  (Functor.obj (HQ) (op (Ur))) n) (HomologicalComplex.homologyπ (MR) n θ)

/-- The actual counit identity of inverse Ext reciprocity identifies its
ordinary inducing coefficient with the prescribed cocycle, without a scalar. -/
theorem inverseHermitianExtCocycleCoefficient_evaluation
    (θ : (MR).cycles n) (β : U ⟶ (KΓ).cycles n)
    (hc : (restrictCompactFunctor r).map (β ≫ (KΓ).iCycles n) ≫
      (adj).counit.app ((I).cocomplex.X n) =
        restrictedHermitianTranspose γQ hB hQ ((MR).iCycles n θ))
    (x : (R.complex.X n).V) (v : U.V) :
    restrictedHermitianEvaluation U γP hC hP (linearMap (coeff β) x) v =
      restrictedHermitianEvaluation (Ur) γQ hB hQ
        (linearMap ((MR).iCycles n θ) x) v := by
  exact bernsteinFiniteHomEquiv_hermitianMate_evaluation D hD hDfin S hS hSfin
    r hP hQ γP hC γQ hB hLie hCoord U (R.complex.X n)
    ((MR).iCycles n θ) (β ≫ (KΓ).iCycles n) hc x v

/-- Every actual closed standard cycle is evaluated by the same inverse
Ext representative and its actual Hermitian transpose. -/
theorem derivedHermitianExtEvaluation_inverse_cocycle :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∀ (θ : (MR).cycles n) (β : U ⟶ (KΓ).cycles n),
    β ≫ (KΓ).homologyπ n =
      (rec).symm (χ θ) ≫ (δ).hom.app (op X) ≫ (ires).hom →
    ∀ (v : U.V) (z : ((J).cycles n).V),
    (evExt) (χ θ) v (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
      conj (restrictedHermitianEvaluation U γP hC hP
        (linearMap (test β) (linearMap ((J).iCycles n) z)) v) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  intro θ β hβ v z
  let f := (rec).symm (χ θ)
  let Φ : U ⟶ (HP).obj (op ((Ind).obj (R.complex.X n))) :=
    (β ≫ (KΓ).iCycles n) ≫ (η).inv.app (op (R.complex.X n))
  have hβv : linearMap ((KΓ).homologyπ n) (linearMap β v) =
      linearMap (ires).hom (linearMap ((δ).hom.app (op X)) (linearMap f v)) := by
    have h := congrArg (fun k ↦ linearMap k v) hβ
    convert h using 1 <;> rfl
  have hΦ : linearMap Φ v = linearMap ((JH).iCycles n)
      (linearMap (HomologicalComplex.cyclesMap (Eco).inv n) (linearMap β v)) := by
    have h := congrArg
      (fun k : (KΓ).cycles n ⟶ (JH).X n ↦ linearMap k (linearMap β v))
      (HomologicalComplex.cyclesMap_i (Eco).inv n)
    convert h.symm using 1 <;> rfl
  have he := derivedHermitianComparisonNatIso_evaluation
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B
    (η) X R n (linearMap f v) (linearMap β v) hβv z
  have hv : (evExt) (χ θ) v (linearMap (a).inv (linearMap ((J).homologyπ n) z)) =
      restrictedHermitianEvaluation ((J).X n) γP hC hP (linearMap Φ v)
        (linearMap ((J).iCycles n) z) := by
    have h := he.symm.trans (congrArg
      (fun q ↦ restrictedHermitianFunctorEvaluation ((J).X n) γP hC hP q
        (linearMap ((J).iCycles n) z)) hΦ.symm)
    convert h using 1 <;> rfl
  exact hv.trans
    ((congrArg (starRingEnd ℂ)
      (restrictedHermitianTranspose_evaluation γP hC hP Φ
        (linearMap ((J).iCycles n) z) v)).trans
          (Complex.conj_conj _)).symm

set_option allowUnsafeReducibility true in
attribute [local irreducible] inverseHermitianExtCocycleTest inverseHermitianExtCocycleCoefficient

variable (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (V : Representations.{u} P) [FiniteDimensional ℂ V.V]

local instance incomingExtRestrictedFinite : FiniteDimensional ℂ (restrictCompact r V).V :=
  inferInstanceAs (FiniteDimensional ℂ V.V)

local notation "VD" => finiteDualModule hB (restrictCompact r V)
local notation "c" => compactCoinvariantHomIso hC hfull D hD i₀ h₀ V
local notation "τ" => bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB V
local notation "E" => Iso.trans (Iso.symm (τ)) (Functor.isoWhiskerLeft (Ind) (c))
local notation "dV" => restrictCompactFiniteDualIso r hC hB V
local notation "DU" => Functor.obj (HP) (op U)

/-- Evaluation on a complete finite incoming representative retains its
original full-compact average and original coefficient morphism. Only the
total standard term is required to be closed. -/
theorem derivedHermitianExtEvaluation_incoming_sum :
    letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
    ∀ (θ : (MR).cycles n) (β : U ⟶ (KΓ).cycles n),
    β ≫ (KΓ).homologyπ n =
      (rec).symm (χ θ) ≫ (δ).hom.app (op X) ≫ (ires).hom →
    ∀ (ζ : V ⟶ (J).cycles n) {α : Type*} (s : Finset α)
      (x : α → (R.complex.X n).V) (φ : α → (VD).V),
    ζ ≫ (J).iCycles n = ∑ i ∈ s,
      (E).hom.app (R.complex.X n)
        ((coinvariantRelations (tensorProduct (R.complex.X n) (VD) hB)).mkQ
          (x i ⊗ₜ[ℂ] φ i)) →
    ∀ (u₀ : U.V) (v₀ : V.V),
    letI : TauCeti.Comodule ℂ C ((DU).V ⊗[ℂ] Module.Dual ℂ V.V) :=
      (tensorProduct (DU) (finiteDualModule hC V) hC).coaction
    (evExt) (χ θ) u₀
        (linearMap (a).inv (linearMap ((J).homologyπ n) (linearMap ζ v₀))) =
      ∑ i ∈ s, conj (restrictedHermitianEvaluation U γP hC hP
        (dualTensorHom ℂ V.V (DU).V
          ((TensorProduct.comm ℂ (DU).V (Module.Dual ℂ V.V))
            (CompactHecke.averageAtTrivial D hD i₀
              (linearMap (coeff β) (x i) ⊗ₜ[ℂ] linearMap (dV).inv (φ i)))) v₀) u₀) := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  intro θ β hβ ζ α s x φ hζ u₀ v₀
  let ev : (V ⟶ (J).X n) →+ ℂ :=
    { toFun f := conj (restrictedHermitianEvaluation U γP hC hP
        (linearMap (test β) (linearMap f v₀)) u₀)
      map_zero' := by simp only [linearMap_zero, LinearMap.zero_apply, map_zero]
      map_add' f g := by simp only [linearMap_add, LinearMap.add_apply, map_add] }
  have hv := derivedHermitianExtEvaluation_inverse_cocycle
    D hD hDfin S hS hSfin r hP hQ γP hC γQ hB lC hlC h₁C lB hlB h₁B
    hLie hCoord X R n U θ β hβ u₀ (linearMap ζ v₀)
  change (evExt) (χ θ) u₀
    (linearMap (a).inv (linearMap ((J).homologyπ n) (linearMap ζ v₀))) =
      ev (ζ ≫ (J).iCycles n) at hv
  have hs : ev (ζ ≫ (J).iCycles n) = ∑ i ∈ s,
      ev ((E).hom.app (R.complex.X n)
        ((coinvariantRelations (tensorProduct (R.complex.X n) (VD) hB)).mkQ
          (x i ⊗ₜ[ℂ] φ i))) :=
    (congrArg ev hζ).trans (map_sum ev _ _)
  refine hv.trans (hs.trans (Finset.sum_congr rfl ?_))
  intro i hi
  have hp := bernsteinCompactIncoming_postcomp_finite_average
    D hD hDfin S hS hSfin r hP hQ hC hB V (DU) hfull i₀ h₀
    (R.complex.X n) (test β) (x i) (φ i)
  change conj (restrictedHermitianEvaluation U γP hC hP
    (linearMap (test β) (linearMap ((E).hom.app (R.complex.X n)
      ((coinvariantRelations (tensorProduct (R.complex.X n) (VD) hB)).mkQ
        (x i ⊗ₜ[ℂ] φ i))) v₀)) u₀) = _
  simpa only [Functor.mapHomologicalComplex_obj_X, inverseHermitianExtCocycleCoefficient,
    linearMap_comp, LinearMap.comp_apply] using
    congrArg (fun L : V.V →ₗ[ℂ] (DU).V ↦
      conj (restrictedHermitianEvaluation U γP hC hP (L v₀) u₀)) hp

end ClassicalFPP.PairHecke
