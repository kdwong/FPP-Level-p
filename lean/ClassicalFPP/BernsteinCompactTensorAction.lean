import ClassicalFPP.BernsteinCompactRelativeProjection
import ClassicalFPP.BernsteinContragredientComposition
import ClassicalFPP.CompactCoinvariantTensorCoherence
import ClassicalFPP.CompactRelativeCoefficientFunctor

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.PairModule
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
  {P : AlgebraicPair C g} {Q : AlgebraicPair B g}
  (r : AlgebraicPair.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  [FiniteDimensional ℂ g] [EnoughProjectives (PairModule.{u} Q)]
  (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (H : LieSubalgebra ℂ g) (M : AlgebraicPair B H)
  (hi : (H.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp M.inclusion = Q.inclusion)
  (hder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  (hM : Function.Surjective M.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (T U : PairModule.{u} P) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]

local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "C₁" => coinvariantFunctor P
local notation "Co" => LieCochain.compactPairRelativeCoefficientFunctor H Q M hQ hi hB
local notation "RH" n => (Co) ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) n
local notation "VR" => bernsteinDerivedCoinvariantIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ
  hB hfull i₀ h₀ H M hi hinc hder hM l hl h₁
local notation "b" W => bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ
  hC hB W hfull i₀ h₀ H M hi hinc hder hM l hl h₁
local notation "q" => bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin r hP hQ
  i₀ h₀ hC hB
local notation "a" => compactCoinvariantHomIso hC hfull D hD i₀ h₀
local notation "t" => tensorRightHomIso hC T U
local notation "T₀" => restrictCompact r T
local notation "U₀" => restrictCompact r U
local notation "TU" => tensorProduct T U hC
local notation "TU₀" => restrictCompact r (TU)
local notation "GT" => tensorRight (finiteDualModule hC T) hC
local notation "GU" => tensorRight (finiteDualModule hC U) hC
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op T)

local instance bernsteinActionTFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance bernsteinActionUFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ U.V)
local instance bernsteinActionTUFinite : FiniteDimensional ℂ (TU).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance bernsteinActionTU₀Finite : FiniteDimensional ℂ (TU₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))

local notation "GT₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "GU₀" => tensorRight (finiteDualModule hB (U₀)) hB
local notation "GTU₀" => tensorRight (finiteDualModule hB (TU₀)) hB
local notation "k" => restrictCompactTensorDualCompIso r hC hB T U

local instance bernsteinActionTProjective : (GT₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB _
local instance bernsteinActionUProjective : (GU₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB _
local instance bernsteinActionTUProjective : (GTU₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB _

set_option maxHeartbeats 1250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Bernstein multiplicity comparison with relative homology is
independent of the chosen projective resolution. -/
theorem bernsteinCompactHomIsoRelativeHomology_resolution
    (X : PairModule.{u} Q) (J J' : ProjectiveResolution X) (n : ℕ) :
    ((b T) X J n).hom = ((b T) X J' n).hom := by
  let φ : ProjectiveResolution.Hom J' J (𝟙 X) :=
    { hom := ProjectiveResolution.lift (𝟙 X) J' J
      hom_f_zero_comp_π_f_zero := by
        rw [ChainComplex.single₀_map_f_zero]
        exact ProjectiveResolution.lift_commutes_zero (𝟙 X) J' J }
  have h := bernsteinCompactHomIsoRelativeHomology_naturality D hD hDfin S hS hSfin r hP hQ
    hC hB T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ (𝟙 X) J' J φ n
  change (F).map (((DInd) n).map (𝟙 X)) ≫ ((b T) X J n).hom =
    ((b T) X J' n).hom ≫ (RH n).map ((GT₀).map (𝟙 X)) at h
  rw [((DInd) n).map_id, (F).map_id, (GT₀).map_id, (RH n).map_id, Category.id_comp] at h
  exact h.trans (Category.comp_id ((b T) X J' n).hom)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
private theorem bernsteinCompactHomIsoRelativeHomology_contragredient
    (W : PairModule.{u} P) [FiniteDimensional ℂ W.V] (X : PairModule.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    let _ : FiniteDimensional ℂ (restrictCompact r W).V := inferInstanceAs (FiniteDimensional ℂ W.V)
    let GW₀ := tensorRight (finiteDualModule hB (restrictCompact r W)) hB
    let _ : GW₀.PreservesProjectiveObjects :=
      tensorRight_preservesProjectiveObjects hB (finiteDualModule hB (restrictCompact r W))
    ((b W) X J n).hom = ((a) W).inv.app (((DInd) n).obj X) ≫
      (C₁).map (((q) W J n).hom) ≫ ((VR) (GW₀.obj X) (GW₀.mapProjectiveResolution J) n).hom := by
  intro _ GW₀ _
  have h := bernsteinCompactHomIsoRelativeHomology_projection D hD hDfin S hS hSfin r hP hQ
    hC hB hfull i₀ h₀ H M hi hinc hder hM l hl h₁ W X J n
  have e := bernsteinDerivedContragredientProjectionObj_hom D hD hDfin S hS hSfin r hP hQ
    i₀ h₀ hC hB W J n
  exact h.trans (congrArg (fun f ↦ ((a) W).inv.app (((DInd) n).obj X) ≫
    (C₁).map f ≫ ((VR) (GW₀.obj X) (GW₀.mapProjectiveResolution J) n).hom) e.symm)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transposition on compact Bernstein multiplicities is transported by the
relative-homology calculation to the canonical tensor map on coefficients. -/
theorem bernsteinCompactHomIsoRelativeHomology_tensor (X : PairModule.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    (t).hom.app (((DInd) n).obj X) ≫ (F).map (((q) U J n).hom) ≫
      ((b T) ((GU₀).obj X) ((GU₀).mapProjectiveResolution J) n).hom ≫ (RH n).map ((k).hom.app X) =
    ((b (TU)) X J n).hom := by
  let J₁ := (GU₀).mapProjectiveResolution J
  let Y := ((DInd) n).obj X
  let Y₁ := ((DInd) n).obj ((GU₀).obj X)
  let p₁ := ((q) U J n).hom
  let p₂ := ((q) T J₁ n).hom
  let p₃ := ((q) (TU) J n).hom
  let a₁ := ((a) T).inv.app ((GU).obj Y)
  let a₂ := ((a) T).inv.app Y₁
  let a₃ := ((a) (TU)).inv.app Y
  let d := (tensorDualCompIso hC T U).hom.app Y
  let c := (k).hom.app X
  let Z := (GT₀).obj ((GU₀).obj X)
  let Z' := (GTU₀).obj X
  let K := (GT₀).mapProjectiveResolution J₁
  let K' := (GTU₀).mapProjectiveResolution J
  let v := ((VR) Z K n).hom
  let v' := ((VR) Z' K' n).hom
  have hm₁ : ((b T) ((GU₀).obj X) J₁ n).hom = a₂ ≫ (C₁).map p₂ ≫ v :=
    bernsteinCompactHomIsoRelativeHomology_contragredient D hD hDfin S hS hSfin r hP hQ
      hC hB hfull i₀ h₀ H M hi hinc hder hM l hl h₁ T ((GU₀).obj X) J₁ n
  have hm₂ : ((b (TU)) X J n).hom = a₃ ≫ (C₁).map p₃ ≫ v' :=
    bernsteinCompactHomIsoRelativeHomology_contragredient D hD hDfin S hS hSfin r hP hQ
      hC hB hfull i₀ h₀ H M hi hinc hder hM l hl h₁ (TU) X J n
  have ha : (F).map p₁ ≫ a₂ = a₁ ≫ (C₁).map ((GT).map p₁) := ((a) T).inv.naturality p₁
  have hb : (t).hom.app Y ≫ a₁ ≫ (C₁).map d = a₃ :=
    compactCoinvariantHomIso_tensor hC T U hfull D hD i₀ h₀ Y
  have hc : v ≫ (RH n).map c = (C₁).map (((DInd) n).map c) ≫ v' :=
    (bernsteinDerivedCoinvariantIsoRelativeHomology_naturality D hD hDfin S hS hSfin r hP hQ
      hB hfull i₀ h₀ H M hi hinc hder hM l hl h₁ c K K' n).symm
  have hp : (GT).map p₁ ≫ p₂ ≫ ((DInd) n).map c = d ≫ p₃ :=
    bernsteinDerivedContragredientProjection_comp D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB T U J n
  have hπ := congrArg ((C₁).map) hp
  simp only [Functor.map_comp] at hπ
  change (t).hom.app Y ≫ (F).map p₁ ≫ ((b T) ((GU₀).obj X) J₁ n).hom ≫ (RH n).map c =
    ((b (TU)) X J n).hom
  rw [hm₁, hm₂]
  simp only [Category.assoc, reassoc_of% ha, hc, reassoc_of% hπ]
  simpa only [Category.assoc] using congrArg (· ≫ (C₁).map p₃ ≫ v') hb

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism into a tensor coefficient acts on Bernstein multiplicities
through its corresponding morphism of relative homology coefficients. -/
theorem bernsteinCompactHomIsoRelativeHomology_tensorCoefficient (X : PairModule.{u} Q)
    (f : X ⟶ (GU₀).obj X) (J : ProjectiveResolution X) (n : ℕ) :
    (F).map (((DInd) n).map f ≫ ((q) U J n).inv) ≫
      (t).inv.app (((DInd) n).obj X) ≫ ((b (TU)) X J n).hom =
    ((b T) X J n).hom ≫ (RH n).map ((GT₀).map f ≫ (k).hom.app X) := by
  let p := (q) U J n
  let Y := ((DInd) n).obj X
  let J₀ := (GU₀).mapProjectiveResolution J
  let K := ((b T) ((GU₀).obj X) J₀ n).hom
  let c := (k).hom.app X
  let φ : ProjectiveResolution.Hom J J₀ f :=
    { hom := ProjectiveResolution.lift f J J₀
      hom_f_zero_comp_π_f_zero := by
        rw [ChainComplex.single₀_map_f_zero]
        exact ProjectiveResolution.lift_commutes_zero f J J₀ }
  have hT : (t).hom.app Y ≫ (F).map p.hom ≫ K ≫ (RH n).map c = ((b (TU)) X J n).hom :=
    bernsteinCompactHomIsoRelativeHomology_tensor D hD hDfin S hS hSfin r hP hQ
      hC hB hfull i₀ h₀ H M hi hinc hder hM l hl h₁ T U X J n
  have hN : (F).map (((DInd) n).map f) ≫ K = ((b T) X J n).hom ≫ (RH n).map ((GT₀).map f) :=
    bernsteinCompactHomIsoRelativeHomology_naturality D hD hDfin S hS hSfin r hP hQ
      hC hB T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ f J J₀ φ n
  have hI : (F).map p.inv ≫ (F).map p.hom = 𝟙 _ :=
    ((F).map_comp p.inv p.hom).symm.trans ((congrArg ((F).map) p.inv_hom_id).trans ((F).map_id _))
  change (F).map (((DInd) n).map f ≫ p.inv) ≫
    (t).inv.app Y ≫ ((b (TU)) X J n).hom =
    ((b T) X J n).hom ≫ (RH n).map ((GT₀).map f ≫ c)
  rw [← hT, (F).map_comp, (RH n).map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% hI, reassoc_of% hN]
  rfl

end ClassicalFPP.PairHecke
