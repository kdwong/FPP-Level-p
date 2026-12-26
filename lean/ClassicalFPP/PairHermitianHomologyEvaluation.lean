import ClassicalFPP.PairHermitianFunctorEvaluation
import ClassicalFPP.PairHermitianDualHomology
import ClassicalFPP.HomologyExactComparison

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

namespace ClassicalFPP.GKModule

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates B g} (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (K : ChainComplex (GKModule.{u} P) ℕ) (n : ℕ)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "Kh" => Functor.obj (Functor.mapHomologicalComplex (D) (ComplexShape.up ℕ)) K.op
local notation "U" => restrictedHermitianDual_homologyIso γ hB hP l hl h₁ K n

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the canonical inverse dual-homology comparison on a cycle
class is evaluation of its dual cocycle on the original cycle representative. -/
theorem restrictedHermitianDual_homologyIso_inv_evaluation
    (α : ((Kh).cycles n).V) (z : (K.cycles n).V) :
    restrictedHermitianFunctorEvaluation (K.X n) γ hB hP
        (linearMap ((Kh).iCycles n) α) (linearMap (K.iCycles n) z) =
      restrictedHermitianFunctorEvaluation (K.homology n) γ hB hP
        (linearMap (U).inv (linearMap ((Kh).homologyπ n) α))
        (linearMap (K.homologyπ n) z) := by
  let _ : (D).PreservesHomology := restrictedHermitianDualFunctor_preservesHomology γ hB hP l hl h₁
  have hs := HomologyComparison.dual_homology_cycles (K.sc n) (D)
  have he := congrArg linearMap hs
  have hv := LinearMap.congr_fun he α
  have heval := congrArg (fun t ↦ restrictedHermitianFunctorEvaluation (K.cycles n) γ hB hP t z) hv
  have hm : restrictedHermitianFunctorEvaluation (K.cycles n) γ hB hP
      (linearMap ((D).map (K.iCycles n).op) (linearMap ((Kh).iCycles n) α)) z =
      restrictedHermitianFunctorEvaluation (K.cycles n) γ hB hP
        (linearMap ((D).map (K.homologyπ n).op)
          (linearMap (U).inv (linearMap ((Kh).homologyπ n) α))) z := by
    convert heval.symm using 1 <;> rfl
  exact (restrictedHermitianFunctorEvaluation_naturality γ hB hP (K.iCycles n)
    (linearMap ((Kh).iCycles n) α) z).symm.trans
      (hm.trans (restrictedHermitianFunctorEvaluation_naturality γ hB hP (K.homologyπ n)
        (linearMap (U).inv (linearMap ((Kh).homologyπ n) α)) z))

/-- Every dual cocycle representing the canonical image of a functional on
homology has the prescribed evaluation on every cycle representative. -/
theorem restrictedHermitianDual_homologyIso_evaluation
    (f : ((D).obj (op (K.homology n))).V) (α : ((Kh).cycles n).V)
    (hα : linearMap ((Kh).homologyπ n) α = linearMap (U).hom f)
    (z : (K.cycles n).V) :
    restrictedHermitianFunctorEvaluation (K.X n) γ hB hP
        (linearMap ((Kh).iCycles n) α) (linearMap (K.iCycles n) z) =
      restrictedHermitianFunctorEvaluation (K.homology n) γ hB hP f (linearMap (K.homologyπ n) z) := by
  have hi : linearMap (U).inv (linearMap (U).hom f) = f := by
    simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply] using
      congrArg (fun a : (D).obj (op (K.homology n)) ⟶ (D).obj (op (K.homology n)) ↦
        linearMap a f) (U).hom_inv_id
  have hf := (congrArg (linearMap (U).inv) hα).trans hi
  exact (restrictedHermitianDual_homologyIso_inv_evaluation γ hB hP l hl h₁ K n α z).trans
    (congrArg (fun t ↦ restrictedHermitianFunctorEvaluation (K.homology n) γ hB hP t
      (linearMap (K.homologyπ n) z)) hf)

end ClassicalFPP.GKModule

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : PairCoordinates C g} {Q : PairCoordinates B g} (r : PairCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  [EnoughProjectives (GKModule.{u} Q)]
  (γ : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (l : WithConv (C →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : C) = 1)
  (X : GKModule.{u} Q) (R : ProjectiveResolution X) (n : ℕ)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Y" => Functor.obj (bernsteinDerived D hD hDfin S hS hSfin r hP hQ n) X
local notation "H" => GKModule.restrictedHermitianDualFunctor γ hC hP
local notation "J" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ)) R.complex
local notation "Jh" => Functor.obj (Functor.mapHomologicalComplex (H) (ComplexShape.up ℕ)) (HomologicalComplex.op (J))
local notation "a" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X R n
local notation "V" => bernsteinDerivedHermitianDualIsoCohomology D hD hDfin S hS hSfin
  r hP hQ γ hC l hl h₁ X R n

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the actual derived Bernstein duality comparison on any
projective resolution is ordinary dual-cocycle evaluation on cycle representatives. -/
theorem bernsteinDerivedHermitianDualIsoCohomology_evaluation
    (f : ((H).obj (op (Y))).V) (α : ((Jh).cycles n).V)
    (hα : GKModule.linearMap ((Jh).homologyπ n) α = GKModule.linearMap (V).hom f)
    (z : ((J).cycles n).V) :
    GKModule.restrictedHermitianFunctorEvaluation ((J).X n) γ hC hP
        (GKModule.linearMap ((Jh).iCycles n) α) (GKModule.linearMap ((J).iCycles n) z) =
      GKModule.restrictedHermitianFunctorEvaluation (Y) γ hC hP f
        (GKModule.linearMap (a).inv (GKModule.linearMap ((J).homologyπ n) z)) := by
  let g := GKModule.linearMap ((H).map (a).inv.op) f
  have hV : (V).hom = (H).map (a).inv.op ≫
      (GKModule.restrictedHermitianDual_homologyIso γ hC hP l hl h₁ (J) n).hom := rfl
  have hh := hα.trans (congrArg (fun t ↦ GKModule.linearMap t f) hV)
  have hα' : GKModule.linearMap ((Jh).homologyπ n) α =
      GKModule.linearMap
        (GKModule.restrictedHermitianDual_homologyIso γ hC hP l hl h₁ (J) n).hom g := by
    convert hh using 1 <;> rfl
  exact (GKModule.restrictedHermitianDual_homologyIso_evaluation γ hC hP l hl h₁
    (J) n g α hα' z).trans
      (GKModule.restrictedHermitianFunctorEvaluation_naturality γ hC hP (a).inv f
        (GKModule.linearMap ((J).homologyπ n) z))

end ClassicalFPP.PairHecke
