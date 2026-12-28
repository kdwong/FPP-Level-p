import ClassicalFPP.BernsteinTensorCurried
import ClassicalFPP.BernsteinTensorComposition
import ClassicalFPP.BernsteinTensorNaturality
import ClassicalFPP.PairTensorDualRestrictionComparison

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

private theorem composeDualProjections {E : Type*} [Category E]
    {A B C D J K L M N O : E}
    {p : A ⟶ B} {u : B ⟶ C} {q : C ⟶ D} {v : D ⟶ J} {b : J ⟶ K}
    {r : B ⟶ L} {d : L ⟶ D} {g : L ⟶ M} {s : M ⟶ N} {w : N ⟶ K}
    {a : A ⟶ O} {h : O ⟶ M} {Z : E} {t : O ⟶ Z} {i : Z ⟶ N}
    {f : A ⟶ C} {c : A ⟶ Z}
    (hu : f = p ≫ u) (ha : c = a ≫ t)
    (hn : u ≫ q = r ≫ d) (hm : d ≫ v ≫ b = g ≫ s ≫ w)
    (hp : p ≫ r ≫ g = a ≫ h) (hf : t ≫ i = h ≫ s) :
    f ≫ (q ≫ v) ≫ b = c ≫ i ≫ w := by
  simp only [hu, ha, Category.assoc, reassoc_of% hn, hm, reassoc_of% hp, reassoc_of% hf]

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

local notation "R" => restrictCompactFunctor r
local notation "T₀" => restrictCompact r T
local notation "U₀" => restrictCompact r U
local notation "TU" => tensorProduct T U hC
local notation "TU₀" => restrictCompact r (TU)
local instance bcFirstRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance bcSecondRestrictedFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ U.V)
local instance bcProductFinite : FiniteDimensional ℂ (TU).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance bcProductRestrictedFinite : FiniteDimensional ℂ (TU₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance bcInducingProductFinite : FiniteDimensional ℂ (tensorProduct (T₀) (U₀) hB).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance bcTensorFunctorFinite :
    FiniteDimensional ℂ (((tensorRight U hC) ⋙ (R)).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance bcRestrictedTensorFunctorFinite :
    FiniteDimensional ℂ (((R) ⋙ tensorRight (U₀) hB).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))

local notation "Tᵛ" => finiteDualModule hC T
local notation "Uᵛ" => finiteDualModule hC U
local notation "TUᵛ" => finiteDualModule hC (TU)
local notation "T₀ᵛ" => finiteDualModule hB (T₀)
local notation "U₀ᵛ" => finiteDualModule hB (U₀)
local notation "TU₀ᵛ" => finiteDualModule hB (TU₀)
local notation "TᵛR" => restrictCompact r (Tᵛ)
local notation "UᵛR" => restrictCompact r (Uᵛ)
local notation "GT" => tensorRight (Tᵛ) hC
local notation "GU" => tensorRight (Uᵛ) hC
local notation "GT₀" => tensorRight (T₀ᵛ) hB
local notation "GU₀" => tensorRight (U₀ᵛ) hB
local notation "GTU₀" => tensorRight (TU₀ᵛ) hB
local notation "RT" => tensorRight (TᵛR) hB
local notation "RU" => tensorRight (UᵛR) hB
local notation "d" => restrictCompactFiniteDualIso r hC hB
local notation "e" => tensorDualFactorIso hC T U
local notation "c" => Iso.app (restrictCompactTensorIso r hC hB U) T
local notation "b" => bernsteinTensorCoefficientAssoc r hC hB (Uᵛ) (Tᵛ)

local notation "k" => restrictCompactTensorDualCompIso r hC hB T U
local notation "aT" => tensorRightFactorNatTrans hB (Iso.hom ((d) T))
local notation "aU" => tensorRightFactorNatTrans hB (Iso.hom ((d) U))
local notation "aTU" => tensorRightFactorNatTrans hB (Iso.hom ((d) (TU)))
local notation "aR" => tensorRightFactorNatTrans hB (CategoryTheory.Functor.map (R) (Iso.hom (e)))
local notation "a" => tensorDualCompIso hC T U

set_option maxHeartbeats 1950000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
private theorem bernsteinContragredientCoefficientComp_compare (X : Representations.{u} Q) :
    (b).hom.app X ≫ (aR).app X ≫ (aTU).app X =
      (RT).map ((aU).app X) ≫ (aT).app ((GU₀).obj X) ≫ (k).hom.app X := by
  let U₁ := (UᵛR)
  let T₁ := (TᵛR)
  let Ψ := (tensorDualCompIso hB (T₀) (U₀)).hom.app X
  have he := congrArg (fun f ↦ f.app X) (tensorDualCompIso_hom hB (T₀) (U₀))
  change (b).hom.app X ≫ (aR).app X ≫ (aTU).app X =
    (RT).map ((aU).app X) ≫ (aT).app ((GU₀).obj X) ≫
      Ψ ≫ tensorRightFactorMap hB X (finiteDualModuleMap hB (c).hom)
  rw [show Ψ = _ from he]
  apply hom_ext
  apply TensorProduct.ext_threefold
  intro x ψ φ
  let c' := (restrictCompactTensorIso r hC hB (Tᵛ)).app (Uᵛ)
  let f := c'.inv ≫ (R).map (e).hom ≫ ((d) (TU)).hom
  let g := (RT).map ((d) U).hom ≫ tensorRightFactorMap hB (U₀ᵛ) ((d) T).hom ≫
    (tensorDualFactorIso hB (T₀) (U₀)).hom ≫ finiteDualModuleMap hB (c).hom
  have hl : linearMap ((b).hom.app X) ((x ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ) =
      x ⊗ₜ[ℂ] linearMap c'.inv (ψ ⊗ₜ[ℂ] φ) := by
    change linearMap (tensorRightFactorMap hB X c'.inv)
      (linearMap (tensorAssocIso hB X U₁ T₁).hom ((x ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ)) = _
    rw [tensorAssocIso_hom_tmul]
    rfl
  let ψ' := linearMap ((d) U).hom ψ
  let φ' := linearMap ((d) T).hom φ
  have hr : linearMap ((RT).map ((aU).app X)) ((x ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ) =
      (x ⊗ₜ[ℂ] ψ') ⊗ₜ[ℂ] φ := by
    change ((linearMap ((aU).app X)).rTensor T₁.V) ((x ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ) = _
    rw [LinearMap.rTensor_tmul]
    rfl
  let f₁ := tensorRightFactorMap hB X (tensorDualFactorIso hB (T₀) (U₀)).hom
  let f₂ := tensorRightFactorMap hB X (finiteDualModuleMap hB (c).hom)
  change linearMap ((aTU).app X) (linearMap ((aR).app X)
      (linearMap ((b).hom.app X) ((x ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ))) =
    linearMap f₂ (linearMap f₁ (linearMap (tensorAssocIso hB X (U₀ᵛ) (T₀ᵛ)).hom
      (linearMap ((aT).app ((GU₀).obj X))
        (linearMap ((RT).map ((aU).app X)) ((x ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ)))))
  rw [hl, hr]
  change _ = linearMap f₂ (linearMap f₁
    (linearMap (tensorAssocIso hB X (U₀ᵛ) (T₀ᵛ)).hom ((x ⊗ₜ[ℂ] ψ') ⊗ₜ[ℂ] φ')))
  rw [tensorAssocIso_hom_tmul]
  change x ⊗ₜ[ℂ] linearMap f (ψ ⊗ₜ[ℂ] φ) = x ⊗ₜ[ℂ] linearMap g (ψ ⊗ₜ[ℂ] φ)
  exact congrArg (fun z : ((tensorProduct (U₁) (T₁) hB).V →ₗ[ℂ] (TU₀ᵛ).V) ↦
    x ⊗ₜ[ℂ] z (ψ ⊗ₜ[ℂ] φ))
    (congrArg (fun f ↦ linearMap f) (restrictCompactTensorDualFactor_square r hC hB T U))

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB
local notation "q" => bernsteinTensorContragredientProjection D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- Two contragredient Bernstein projections agree with the single projection
for the dual of the tensor product. -/
theorem bernsteinTensorContragredientProjection_comp (X : Representations.{u} Q) :
    (GT).map (((q) U).hom.app X) ≫ ((q) T).hom.app ((GU₀).obj X) ≫ (Ind).map ((k).hom.app X) =
      (a).hom.app ((Ind).obj X) ≫ ((q) (TU)).hom.app X := by
  let pU := (p) (Uᵛ)
  let pT := (p) (Tᵛ)
  let pD := (p) (tensorProduct (Uᵛ) (Tᵛ) hC)
  let pTU := (p) (TUᵛ)
  let mU := (aU).app X
  let mT := (aT).app ((GU₀).obj X)
  let mD := (aTU).app X
  let α := (tensorRightAssocIso hC (Uᵛ) (Tᵛ)).hom.app ((Ind).obj X)
  let δ := tensorRightFactorMap hC ((Ind).obj X) (e).hom
  let β := (k).hom.app X
  let γ := (b).hom.app X
  let ρ := (aR).app X
  have hA : (a).hom.app ((Ind).obj X) = α ≫ δ :=
    congrArg (fun f ↦ f.app ((Ind).obj X)) (tensorDualCompIso_hom hC T U)
  have hn : (GT).map ((Ind).map mU) ≫ pT.hom.app ((GU₀).obj X) =
      pT.hom.app ((RU).obj X) ≫ (Ind).map ((RT).map mU) := pT.hom.naturality mU
  have hc : ((RT).map mU) ≫ mT ≫ β = γ ≫ ρ ≫ mD :=
    (bernsteinContragredientCoefficientComp_compare r hC hB T U X).symm
  have hp : (GT).map (pU.hom.app X) ≫ pT.hom.app ((RU).obj X) ≫ (Ind).map γ =
      α ≫ pD.hom.app X :=
    bernsteinTensorProjection_comp D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (Uᵛ) (Tᵛ) X
  have hf : δ ≫ pTU.hom.app X = pD.hom.app X ≫ (Ind).map ρ :=
    bernsteinTensorProjection_factorIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (e) X
  have hu : (GT).map (pU.hom.app X ≫ (Ind).map mU) =
      (GT).map (pU.hom.app X) ≫ (GT).map ((Ind).map mU) := (GT).map_comp _ _
  have hm : (Ind).map ((RT).map mU) ≫ (Ind).map mT ≫ (Ind).map β =
      (Ind).map γ ≫ (Ind).map ρ ≫ (Ind).map mD := by
    simpa only [Functor.map_comp] using congrArg ((Ind).map) hc
  change (GT).map (pU.hom.app X ≫ (Ind).map mU) ≫
      (pT.hom.app ((GU₀).obj X) ≫ (Ind).map mT) ≫ (Ind).map β =
    (a).hom.app ((Ind).obj X) ≫ pTU.hom.app X ≫ (Ind).map mD
  exact composeDualProjections hu hA hn hm hp hf

section Derived

variable [EnoughProjectives (Representations.{u} Q)]

local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "qD" => bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB

attribute [local instance] tensorRight_preservesProjectiveObjects

attribute [local irreducible] bernsteinFunctor

private theorem compAssocOfDualEq {E : Type*} [Category E] {W X Y Z : E}
    {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {rhs : W ⟶ Z}
    (H : (f ≫ g) ≫ h = rhs) : f ≫ g ≫ h = rhs := (Category.assoc _ _ _).symm.trans H

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- Successive projections with contragredient coefficients agree with the
single projection in every left derived degree. -/
theorem bernsteinDerivedContragredientProjection_comp {X : Representations.{u} Q}
    (J : ProjectiveResolution X) (n : ℕ) :
    (GT).map (((qD) U J n).hom) ≫ ((qD) T (X := (GU₀).obj X) ((GU₀).mapProjectiveResolution J) n).hom ≫
      ((LInd) n).map ((k).hom.app X) =
    (a).hom.app (((LInd) n).obj X) ≫ ((qD) (TU) J n).hom := by
  have h := LeftDerived.projectionIsoObj_comp_naturality
    (L₀ := (Ind)) (L₁ := (Ind)) (L₂ := (Ind)) (F := (GU₀)) (G := (GT₀)) (S := (GTU₀))
    ((q) U) ((q) T) ((q) (TU))
    (a).hom (k).hom (fun Y ↦ by
      change (a).hom.app ((Ind).obj Y) ≫ ((q) (TU)).hom.app Y =
        (𝟙 _ ≫ (GT).map (((q) U).hom.app Y) ≫ 𝟙 _ ≫ ((q) T).hom.app ((GU₀).obj Y)) ≫
          (Ind).map ((k).hom.app Y)
      simp only [Category.id_comp, Category.assoc]
      exact (bernsteinTensorContragredientProjection_comp D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hC hB T U Y).symm) J n
  exact compAssocOfDualEq h

end Derived

end ClassicalFPP.PairHecke
