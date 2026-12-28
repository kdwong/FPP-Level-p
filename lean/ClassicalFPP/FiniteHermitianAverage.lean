import ClassicalFPP.FiniteHermitianDualIso
import ClassicalFPP.FiniteCompactAverage

noncomputable section

open CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u
variable {C g ι : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [DecidableEq ι] {P : GKCoordinates C g} [P.Presentation]
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (γ : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hfull : Function.Surjective P.inclusion)
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

local notation "DH" => restrictedHermitianDual T γ hC hP
local notation "TD" => finiteDualModule hC T
local notation "Y" => tensorProduct (DH) (TD) hC
local notation "TT" => tensorProduct T (TD) hC

include hfull h₀ in
/-- The normalized compact average with Hermitian-dual coefficients
is evaluated using the invariant form on the finite compact type.
Its scalar is the inverse-form contraction divided by the type dimension. -/
theorem compactHermitianAverage_evaluation (hT : T.IsIrreducible)
    (H : T.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate) :
    let e := finiteInvariantHermitianDualIso T γ hC hP H hH
    letI : TauCeti.Comodule ℂ C ((DH).V ⊗[ℂ] Module.Dual ℂ T.V) := (Y).coaction
    ∀ (w : (Y).V) (u v : T.V),
      restrictedHermitianEvaluation T γ hC hP
          (dualTensorHom ℂ T.V (DH).V
            ((TensorProduct.comm ℂ (DH).V (Module.Dual ℂ T.V))
              (CompactHecke.averageAtTrivial D hD i₀ w)) v) u =
        (contractRight ℂ T.V (TensorProduct.map (linearMap e.inv) LinearMap.id w) /
          (Module.finrank ℂ T.V : ℂ)) * H.toForm u v := by
  intro e
  letI : TauCeti.Comodule ℂ C ((DH).V ⊗[ℂ] Module.Dual ℂ T.V) := (Y).coaction
  intro w u v
  let F := (tensorRight (TD) hC).map e.inv
  let L := compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T (DH)
    ((coinvariantRelations (Y)).mkQ w)
  let a : ℂ := contractRight ℂ T.V
    (TensorProduct.map (linearMap e.inv) LinearMap.id w) / (Module.finrank ℂ T.V : ℂ)
  have hn := compactCoinvariantHomEquiv_postcomp hC hfull D hD i₀ h₀ T (DH)
    e.inv ((coinvariantRelations (Y)).mkQ w)
  have hn' : compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T T
      ((coinvariantRelations (TT)).mkQ (linearMap F w)) = L ≫ e.inv := by
    exact (congrArg (compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T T)
      (coinvariantFunctor_map_mkQ F w)).symm.trans hn
  have hs := compactCoinvariantHomEquiv_self_mkQ T hC hfull D hD i₀ h₀ hT (linearMap F w)
  have hp : linearMap (L ≫ e.inv) = a • LinearMap.id :=
    (congrArg linearMap hn'.symm).trans hs
  have hv : linearMap e.inv (linearMap L v) = a • v := by
    simpa only [linearMap_comp, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply] using LinearMap.congr_fun hp v
  have hinv : linearMap e.hom (linearMap e.inv (linearMap L v)) = linearMap L v := by
    simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply] using
      congrArg (fun k ↦ linearMap k (linearMap L v)) e.inv_hom_id
  have hL : linearMap L v = a • linearMap e.hom v := by
    calc
      _ = linearMap e.hom (linearMap e.inv (linearMap L v)) := hinv.symm
      _ = linearMap e.hom (a • v) := congrArg (linearMap e.hom) hv
      _ = _ := map_smul (linearMap e.hom) a v
  have he : e.hom = H.toDualMorphism hC hP := rfl
  have hh := congrArg (fun z ↦ restrictedHermitianEvaluation T γ hC hP z u) hL
  have hh' : restrictedHermitianEvaluation T γ hC hP (linearMap L v) u = a * H.toForm u v := by
    simpa only [he, map_smul, LinearMap.smul_apply,
      InvariantHermitianForm.toDualMorphism_evaluation, smul_eq_mul] using hh
  have hm := congrArg (fun k : T.V →ₗ[ℂ] (DH).V ↦
      restrictedHermitianEvaluation T γ hC hP (k v) u)
    (compactCoinvariantHomEquiv_mkQ hC hfull D hD i₀ h₀ T (DH) w)
  exact hm.symm.trans hh'

end ClassicalFPP.Representations
