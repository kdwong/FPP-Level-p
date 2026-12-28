import ClassicalFPP.BernsteinTensorGenerator
import ClassicalFPP.BernsteinCompactGeneration
import ClassicalFPP.PairTensorMatrixCoefficient
import ClassicalFPP.PairTensorCoherence
import ClassicalFPP.PairTensorCoinvariantAdjunction
import ClassicalFPP.LeftDerivedCoherence
import ClassicalFPP.ZuckermanTensorProjection

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T U : Representations.{u} P) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]

local notation "T₀" => restrictCompact r T
local notation "U₀" => restrictCompact r U
local notation "TU" => tensorProduct T U hC
local notation "TU₀" => restrictCompact r (TU)
local notation "FT" => tensorRight T hC
local notation "FU" => tensorRight U hC
local notation "FTU" => tensorRight (TU) hC
local notation "FT₀" => tensorRight (T₀) hB
local notation "FU₀" => tensorRight (U₀) hB
local notation "FTU₀" => tensorRight (TU₀) hB
local notation "R" => restrictCompactFunctor r
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB
local notation "ξ" => CompactHecke.regularDensityEquiv D hD hDfin i₀ h₀
local notation "ρ" => compactTensorQuotient D hD hDfin P hP
local notation "J" => CompactHecke.algebra D
local notation "M" => bernsteinTmul D hD hDfin S hS hSfin r hP hQ
local notation "a" => tensorRightAssocIso hC T U

local instance tensorFinite : FiniteDimensional ℂ (TU).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))

/-- Reassociation of the tensor factors after compact restriction. -/
def bernsteinTensorCoefficientAssoc : (FT₀) ⋙ (FU₀) ≅ (FTU₀) :=
  tensorRightAssocIso hB (T₀) (U₀) ≪≫
    tensorRightFactorIso hB (((restrictCompactTensorIso r hC hB U).symm).app T)

local notation "a₀" => bernsteinTensorCoefficientAssoc r hC hB T U

set_option maxHeartbeats 560000 in
set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V] in
private theorem bernsteinTensorCoefficientAssoc_tmul
    (X : Representations.{u} Q) (x : X.V) (t : T.V) (u : U.V) :
    linearMap ((a₀).hom.app X) ((x ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] u) = x ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] u) := by
  let c := restrictCompactTensorIso r hC hB U
  have h : linearMap (c.inv.app T) (t ⊗ₜ[ℂ] u) = t ⊗ₜ[ℂ] u := by
    have H := LinearMap.congr_fun (congrArg (fun f : (TU₀) ⟶ (TU₀) ↦ linearMap f)
      (c.app T).hom_inv_id) (t ⊗ₜ[ℂ] u)
    exact H
  change linearMap (tensorRightFactorMap hB X (c.inv.app T))
      (linearMap (tensorAssocIso hB X (T₀) (U₀)).hom ((x ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] u)) =
    x ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] u)
  rw [tensorAssocIso_hom_tmul]
  exact congrArg (fun y : (TU₀).V ↦ x ⊗ₜ[ℂ] y) h

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- Two successive Bernstein tensor projections agree with the tensor product
projection under reassociation of the two factors. -/
theorem bernsteinTensorProjection_comp (X : Representations.{u} Q) :
    (FU).map (((p) T).hom.app X) ≫ ((p) U).hom.app ((FT₀).obj X) ≫
      (Ind).map ((a₀).hom.app X) =
    (a).hom.app ((Ind).obj X) ≫ ((p) (TU)).hom.app X := by
  let X₁ := (FT₀).obj X
  let X₂ := (FU₀).obj X₁
  let Y := (FTU₀).obj X
  let Z := (FU).obj ((FT).obj ((Ind).obj X))
  let f : Z ⟶ (Ind).obj Y :=
    (FU).map (((p) T).hom.app X) ≫ ((p) U).hom.app X₁ ≫ (Ind).map ((a₀).hom.app X)
  let g : Z ⟶ (Ind).obj Y := (a).hom.app ((Ind).obj X) ≫ ((p) (TU)).hom.app X
  change f = g
  apply hom_ext
  apply TensorProduct.ext_threefold
  intro v t u
  let G := bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ X
  obtain ⟨w, rfl⟩ := bernsteinCompactGenerator_surjective D hD hDfin S hS hSfin r hP hQ X v
  let L₁ := ((TensorProduct.mk ℂ ((Ind).obj X).V T.V).flip t).comp G
  let L₂ := ((TensorProduct.mk ℂ ((FT).obj ((Ind).obj X)).V U.V).flip u).comp L₁
  have h : (linearMap f).comp L₂ = (linearMap g).comp L₂ := by
    apply TensorProduct.ext'
    intro s x
    obtain ⟨z, rfl⟩ := (ξ).surjective s
    let b := Module.finBasis ℂ T.V
    let c := Module.finBasis ℂ U.V
    let _ := T.coaction
    let _ := U.coaction
    let _ : TauCeti.Comodule ℂ C (T.V ⊗[ℂ] U.V) := (TU).coaction
    let B (i : Fin (Module.finrank ℂ T.V)) := matrixCoefficient (C := C) (b.coord i) t
    let E (j : Fin (Module.finrank ℂ U.V)) := matrixCoefficient (C := C) (c.coord j) u
    let F (i : Fin (Module.finrank ℂ T.V)) (j : Fin (Module.finrank ℂ U.V)) :=
      (M) Y ((ρ) ((ξ) (z * (B i * E j)))) (x ⊗ₜ[ℂ] (b i ⊗ₜ[ℂ] c j))
    let pT := linearMap (((p) T).hom.app X)
    let pU := linearMap (((p) U).hom.app X₁)
    let pTU := linearMap (((p) (TU)).hom.app X)
    let m := linearMap ((Ind).map ((a₀).hom.app X))
    have hT : pT ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] t) =
        ∑ i, (M) X₁ ((ρ) ((ξ) (z * B i))) (x ⊗ₜ[ℂ] b i) :=
      bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T b X z x t
    have hU (i : Fin (Module.finrank ℂ T.V)) :
        pU ((M) X₁ ((ρ) ((ξ) (z * B i))) (x ⊗ₜ[ℂ] b i) ⊗ₜ[ℂ] u) =
          ∑ j, (M) X₂ ((ρ) ((ξ) ((z * B i) * E j))) ((x ⊗ₜ[ℂ] b i) ⊗ₜ[ℂ] c j) :=
      bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB
        U c X₁ (z * B i) (x ⊗ₜ[ℂ] b i) u
    have hm (i : Fin (Module.finrank ℂ T.V)) (j : Fin (Module.finrank ℂ U.V)) :
        m ((M) X₂ ((ρ) ((ξ) ((z * B i) * E j))) ((x ⊗ₜ[ℂ] b i) ⊗ₜ[ℂ] c j)) = F i j := by
      let q := (a₀).hom.app X
      have hi := bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ X₂ (linearMap q)
        (morphism_intertwines q) ((ρ) ((ξ) ((z * B i) * E j))) ((x ⊗ₜ[ℂ] b i) ⊗ₜ[ℂ] c j)
      exact hi.trans ((congrArg ((M) Y ((ρ) ((ξ) ((z * B i) * E j))))
        (bernsteinTensorCoefficientAssoc_tmul r hC hB T U X x (b i) (c j))).trans
          (congrArg (fun d : C ↦ (M) Y ((ρ) ((ξ) d))
            (x ⊗ₜ[ℂ] (b i ⊗ₜ[ℂ] c j))) (mul_assoc z (B i) (E j))))
    let d := b.tensorProduct c
    have hTU : pTU ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] u)) = ∑ i, ∑ j, F i j := by
      refine (bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hC hB (TU) d X z x (t ⊗ₜ[ℂ] u)).trans ?_
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (M) Y ((ρ) ((ξ) (z * matrixCoefficient (C := C) ((b.tensorProduct c).coord (i, j))
        (t ⊗ₜ[ℂ] u)))) (x ⊗ₜ[ℂ] (b.tensorProduct c) (i, j)) = F i j
      rw [matrixCoefficient_tensorBasis hC T U b c i j t u, Module.Basis.tensorProduct_apply]
    let y := (M) X ((ρ) ((ξ) z)) x
    change m (pU ((pT.rTensor U.V) ((y ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] u))) =
      pTU (linearMap (tensorAssocIso hC ((Ind).obj X) T U).hom ((y ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] u))
    rw [LinearMap.rTensor_tmul, tensorAssocIso_hom_tmul]
    change m (pU (pT ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] u)) =
      pTU ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] u))
    rw [hTU, hT, TensorProduct.sum_tmul, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hU, map_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ hm i j)
  exact LinearMap.congr_fun h w

section Derived

variable [EnoughProjectives (Representations.{u} Q)]

local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "pD" => bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB

local instance firstCoefficientFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance secondCoefficientFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ U.V)
local instance productCoefficientFinite : FiniteDimensional ℂ (TU₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (TU).V)
local instance secondCoefficientProjects : (FU₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (U₀)
local instance productCoefficientProjects : (FTU₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (TU₀)

local instance firstCoefficientProjects : (FT₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (T₀)

attribute [local irreducible] bernsteinFunctor

private theorem compAssocOfEq {E : Type*} [Category E] {W X Y Z : E}
    {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {rhs : W ⟶ Z}
    (H : (f ≫ g) ≫ h = rhs) : f ≫ g ≫ h = rhs := (Category.assoc _ _ _).symm.trans H

set_option maxHeartbeats 1450000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor composition identity holds in each left derived degree. -/
theorem bernsteinDerivedTensorProjection_comp {X : Representations.{u} Q}
    (P' : ProjectiveResolution X) (n : ℕ) :
    (FU).map (((pD) T P' n).hom) ≫ ((pD) U (X := (FT₀).obj X) ((FT₀).mapProjectiveResolution P') n).hom ≫
      ((LInd) n).map ((a₀).hom.app X) =
    (a).hom.app (((LInd) n).obj X) ≫ ((pD) (TU) P' n).hom := by
  have h := LeftDerived.projectionIsoObj_comp_naturality ((p) T) ((p) U) ((p) (TU))
    (a).hom (a₀).hom (fun Y ↦ by
      change (a).hom.app ((Ind).obj Y) ≫ ((p) (TU)).hom.app Y =
        (𝟙 _ ≫ (FU).map (((p) T).hom.app Y) ≫ 𝟙 _ ≫ ((p) U).hom.app ((FT₀).obj Y)) ≫
          (Ind).map ((a₀).hom.app Y)
      simp only [Category.id_comp, Category.assoc]
      exact (bernsteinTensorProjection_comp D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hC hB T U Y).symm) P' n
  exact compAssocOfEq h

end Derived

end ClassicalFPP.PairHecke
