import ClassicalFPP.CompactRestrictionTensorBidual
import ClassicalFPP.BernsteinCompactIncomingEvaluation

noncomputable section

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u
variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (Y : Representations.{u} P) (W : ModuleCat.{u} ℂ)

local instance tensorCoinvariantRestrictionFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "Tr" => restrictCompact r T
local notation "Yr" => restrictCompact r Y
local notation "U" => finiteDualModule hC T
local notation "TD" => finiteDualModule hB (Tr)
local notation "d" => restrictCompactFiniteDualIso r hC hB T
local notation "A" => tensorCoinvariantAdjunction hC T
local notation "B" => tensorCoinvariantAdjunction hB (Tr)
local notation "R" => trivialCoefficientsFunctor P ⋙ tensorRight T hC
local notation "Cₜ" => restrictCompactTrivialTensorIso r hB hC T

/-- Ordinary compact restriction preserves the tensor-coinvariant adjunction
on the original quotient tensors, with the actual restricted dual isomorphism. -/
theorem tensorCoinvariantAdjunction_restrict_mkQ
    (f : Y ⟶ (R).obj W) (y : Y.V) (φ : (TD).V) :
    (((B).homEquiv (Yr) W).symm
      ((restrictCompactFunctor r).map f ≫ (Cₜ).hom.app W))
        ((coinvariantRelations (tensorProduct (Yr) (TD) hB)).mkQ (y ⊗ₜ[ℂ] φ)) =
      (((A).homEquiv Y W).symm f)
        ((coinvariantRelations (tensorProduct Y (U) hC)).mkQ
          (y ⊗ₜ[ℂ] linearMap (d).inv φ)) := by
  have hc : linearMap ((restrictCompactFunctor r).map f ≫ (Cₜ).hom.app W) y =
      linearMap f y := by
    have hi : linearMap ((Cₜ).hom.app W) = LinearMap.id := by
      apply TensorProduct.ext'
      intro w t
      rfl
    exact LinearMap.congr_fun hi (linearMap f y)
  simp only [tensorCoinvariantAdjunction, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    Adjunction.comp_homEquiv,
    coinvariantAdjunction, tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change tensorDualEval hB (TD) (trivialCoefficients Q W)
      (linearMap (tensorRightFactorMap hB (trivialCoefficients Q W)
        (finiteDualModuleBidualIso hB (Tr)).hom)
        (linearMap ((restrictCompactFunctor r).map f ≫ (Cₜ).hom.app W) y)) φ =
    tensorDualEval hC (U) (trivialCoefficients P W)
      (linearMap (tensorRightFactorMap hC (trivialCoefficients P W)
        (finiteDualModuleBidualIso hC T).hom) (linearMap f y)) (linearMap (d).inv φ)
  rw [hc]
  generalize linearMap f y = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | tmul w t =>
    change tensorDualEval hB (TD) (trivialCoefficients Q W)
        (w ⊗ₜ[ℂ] (Module.evalEquiv ℂ (Tr).V) t) φ =
      tensorDualEval hC (U) (trivialCoefficients P W)
        (w ⊗ₜ[ℂ] (Module.evalEquiv ℂ T.V) t) (linearMap (d).inv φ)
    rw [tensorDualEval_tmul, tensorDualEval_tmul]
    have hd : linearMap (d).inv φ = φ := by
      have h := LinearMap.congr_fun (congrArg (fun k ↦ linearMap k) (d).inv_hom_id) φ
      exact h
    rw [hd]
    rfl

end ClassicalFPP.Representations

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
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (Y : Representations.{u} P) [FiniteDimensional ℂ Y.V]

local instance counitTransferRestrictedFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Res" => restrictCompactFunctor r
local notation "Tr" => restrictCompact r T
local notation "Yr" => restrictCompact r Y
local notation "U" => finiteDualModule hC T
local notation "TD" => finiteDualModule hB (Tr)
local notation "G" => tensorRight (U) hC ⋙ coinvariantFunctor P
local notation "G₀" => tensorRight (TD) hB ⋙ coinvariantFunctor Q
local notation "RP" => trivialCoefficientsFunctor P ⋙ tensorRight T hC
local notation "AP" => tensorCoinvariantAdjunction hC T
local notation "AQ" => tensorCoinvariantAdjunction hB (Tr)
local notation "W" => Functor.obj (G) Y
local notation "Cₜ" => restrictCompactTrivialTensorIso r hB hC T
local notation "τ" => bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
local notation "βY" => bernsteinFiniteHomEquiv D hD hDfin S hS hSfin r hP hQ Y
local notation "ε" => LinearEquiv.symm ((βY) (Yr)) (𝟙 (Yr))
local notation "unitMap" => Adjunction.homEquiv (AP) Y (W) (𝟙 (W))
local notation "ur" => CategoryTheory.Functor.map (Res) (unitMap) ≫ NatTrans.app (Iso.hom (Cₜ)) (W)
local notation "f₀" => Equiv.symm (Adjunction.homEquiv (AQ) (Yr) (W)) (ur)
local notation "hT" => hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP T
local notation "hY" => hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP Y
local notation "hRT" => hasCommonCompactUnit_trivialTensor D hD hDfin hP hC T (W) (hT)
local notation "βR" => bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ
  (Functor.obj (RP) (W)) (hRT) (Yr)

/-- Inverse original tensor-coinvariant transfer followed by the ordinary
finite counit is the restricted tensor-adjunction unit's original transpose. -/
theorem bernsteinTensorCoinvariantIso_finiteCounit :
    (τ).inv.app (Yr) ≫ (G).map (ε) = f₀ := by
  have hτ₀ := bernsteinTensorCoinvariantIso_reciprocity D hD hDfin S hS hSfin
    r hP hQ hC hB T (Yr) (W) (f₀)
  have hτ : (βR) ((AP).homEquiv ((Ind).obj (Yr)) (W) ((τ).hom.app (Yr) ≫ (f₀))) ≫
      (Cₜ).hom.app (W) = ur :=
    hτ₀.trans (((AQ).homEquiv (Yr) (W)).apply_symm_apply (ur))
  have hn : (AP).homEquiv ((Ind).obj (Yr)) (W) ((G).map (ε)) = (ε) ≫ (unitMap) := by
    simpa only [Category.comp_id] using
      (AP).homEquiv_naturality_left (ε) (𝟙 (W))
  have hp := bernsteinHomEquivOfCommonUnit_postcomp D hD hDfin S hS hSfin
    r hP hQ Y (hY) (Yr) (hRT) (ε) (unitMap)
  have hε : (βY) (Yr) (ε) = 𝟙 (Yr) := LinearEquiv.apply_symm_apply _ _
  have hβ : (βR) ((AP).homEquiv ((Ind).obj (Yr)) (W) ((G).map (ε))) = (Res).map (unitMap) :=
    (congrArg (βR) hn).trans (hp.trans
      ((congrArg (fun v ↦ v ≫ (Res).map (unitMap)) hε).trans (Category.id_comp _)))
  have htest := congrArg (fun v ↦ v ≫ (Cₜ).hom.app (W)) hβ
  have he := (βR).injective ((cancel_mono ((Cₜ).hom.app (W))).mp (hτ.trans htest.symm))
  have hf := ((AP).homEquiv ((Ind).obj (Yr)) (W)).injective he
  have hi := congrArg (fun v ↦ (τ).inv.app (Yr) ≫ v) hf
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using hi.symm


local notation "d" => restrictCompactFiniteDualIso r hC hB T

/-- On the original quotient tensors, the original finite counit sends inverse
Bernstein transfer to the original full-compact coinvariant class. -/
theorem bernsteinTensorCoinvariantIso_finiteCounit_mkQ (y : Y.V) (φ : (TD).V) :
    (G).map (ε) ((τ).inv.app (Yr)
        ((coinvariantRelations (tensorProduct (Yr) (TD) hB)).mkQ (y ⊗ₜ[ℂ] φ))) =
      (coinvariantRelations (tensorProduct Y (U) hC)).mkQ
        (y ⊗ₜ[ℂ] linearMap (d).inv φ) := by
  let ξ := (coinvariantRelations (tensorProduct (Yr) (TD) hB)).mkQ (y ⊗ₜ[ℂ] φ)
  have h := congrArg (fun p ↦ p ξ)
    (bernsteinTensorCoinvariantIso_finiteCounit D hD hDfin S hS hSfin r hP hQ hC hB T Y)
  change (G).map (ε) ((τ).inv.app (Yr) ξ) = (f₀) ξ at h
  have hr := tensorCoinvariantAdjunction_restrict_mkQ r hC hB T Y (W) (unitMap) y φ
  have hu := ((AP).homEquiv Y (W)).symm_apply_apply (𝟙 (W))
  exact h.trans (hr.trans (congrArg (fun p ↦ p
    ((coinvariantRelations (tensorProduct Y (U) hC)).mkQ
      (y ⊗ₜ[ℂ] linearMap (d).inv φ))) hu))

variable (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

local notation "c" => compactCoinvariantHomIso hC hfull D hD i₀ h₀ T
local notation "E" => Iso.trans (Iso.symm (τ)) (Functor.isoWhiskerLeft (Ind) (c))

/-- The actual averaged incoming comparison, followed by its ordinary finite
counit, has the original full-compact averaging normalization. -/
theorem bernsteinCompactIncoming_finiteCounit_mkQ (y : Y.V) (φ : (TD).V) :
    ((E).hom.app (Yr)
        ((coinvariantRelations (tensorProduct (Yr) (TD) hB)).mkQ (y ⊗ₜ[ℂ] φ))) ≫ (ε) =
      compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T Y
        ((coinvariantRelations (tensorProduct Y (U) hC)).mkQ
          (y ⊗ₜ[ℂ] linearMap (d).inv φ)) := by
  let ξ := (coinvariantRelations (tensorProduct (Yr) (TD) hB)).mkQ (y ⊗ₜ[ℂ] φ)
  have hn := congrArg (fun p ↦ p ((τ).inv.app (Yr) ξ)) ((c).hom.naturality (ε))
  change (c).hom.app Y ((G).map (ε) ((τ).inv.app (Yr) ξ)) =
    ((E).hom.app (Yr) ξ) ≫ (ε) at hn
  exact hn.symm.trans (congrArg ((c).hom.app Y)
    (bernsteinTensorCoinvariantIso_finiteCounit_mkQ D hD hDfin S hS hSfin
      r hP hQ hC hB T Y y φ))

/-- Every finite ordinary Bernstein test evaluates the original incoming
coefficient by its original inducing-coefficient morphism and compact average. -/
theorem bernsteinCompactIncoming_postcomp_finite_mkQ
    (X : Representations.{u} Q) (p : (Ind).obj X ⟶ Y) (x : X.V) (φ : (TD).V) :
    ((E).hom.app X
        ((coinvariantRelations (tensorProduct X (TD) hB)).mkQ (x ⊗ₜ[ℂ] φ))) ≫ p =
      compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T Y
        ((coinvariantRelations (tensorProduct Y (U) hC)).mkQ
          (linearMap ((βY) X p) x ⊗ₜ[ℂ] linearMap (d).inv φ)) := by
  have h := bernsteinCompactIncoming_postcomp_finite D hD hDfin S hS hSfin r hP hQ
    hC hB hfull i₀ h₀ T X Y p
    ((coinvariantRelations (tensorProduct X (TD) hB)).mkQ (x ⊗ₜ[ℂ] φ))
  have hm : (G₀).map ((βY) X p)
      ((coinvariantRelations (tensorProduct X (TD) hB)).mkQ (x ⊗ₜ[ℂ] φ)) =
      (coinvariantRelations (tensorProduct (Yr) (TD) hB)).mkQ
        (linearMap ((βY) X p) x ⊗ₜ[ℂ] φ) := rfl
  rw [hm] at h
  exact h.trans (bernsteinCompactIncoming_finiteCounit_mkQ D hD hDfin S hS hSfin
    r hP hQ hC hB T Y hfull i₀ h₀ (linearMap ((βY) X p) x) φ)

/-- The scalar evaluation retains the actual normalized algebraic average. -/
theorem bernsteinCompactIncoming_postcomp_finite_average
    (X : Representations.{u} Q) (p : (Ind).obj X ⟶ Y) (x : X.V) (φ : (TD).V) :
    letI : TauCeti.Comodule ℂ C (Y.V ⊗[ℂ] Module.Dual ℂ T.V) := (tensorProduct Y (U) hC).coaction
    linearMap (((E).hom.app X
        ((coinvariantRelations (tensorProduct X (TD) hB)).mkQ (x ⊗ₜ[ℂ] φ))) ≫ p) =
      dualTensorHom ℂ T.V Y.V
        ((TensorProduct.comm ℂ Y.V (Module.Dual ℂ T.V))
          (CompactHecke.averageAtTrivial D hD i₀
            (linearMap ((βY) X p) x ⊗ₜ[ℂ] linearMap (d).inv φ))) := by
  rw [bernsteinCompactIncoming_postcomp_finite_mkQ D hD hDfin S hS hSfin
    r hP hQ hC hB T Y hfull i₀ h₀ X p x φ]
  exact compactCoinvariantHomEquiv_mkQ hC hfull D hD i₀ h₀ T Y _

end ClassicalFPP.PairHecke
