import ClassicalFPP.BernsteinCoinvariants
import ClassicalFPP.BernsteinTensorCoinvariants
import ClassicalFPP.BernsteinOrdinaryTensorReciprocity
import ClassicalFPP.CompactRestrictionTensorBidual

noncomputable section
open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke
universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g]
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
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Res" => restrictCompactFunctor r
local notation "U" => finiteDualModule hC T
local notation "U₀" => restrictCompact r (U)
local instance coinvariantProjectionRestrictedFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance coinvariantProjectionRestrictedDualFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))
local notation "V" => finiteDualModule hB (restrictCompact r T)
local notation "H" => tensorRight (U₀) hB
local notation "H'" => tensorRight (V) hB
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (U)
local notation "q" => bernsteinCoinvariantIso D hD hDfin S hS hSfin r hP hQ hB
local notation "qT" => bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
local notation "d" => restrictCompactFiniteDualIso r hC hB T
local notation "E" => bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor coinvariant transfer is the tensor projection followed by ordinary coinvariant transfer. -/
theorem bernsteinTensorCoinvariantIso_projection (X : Representations.{u} Q) :
    (qT).hom.app X = (coinvariantFunctor P).map ((p).hom.app X) ≫
      (q).hom.app ((H).obj X) ≫
        (coinvariantFunctor Q).map (tensorRightFactorMap hB X (d).hom) := by
  let W := (coinvariantFunctor Q).obj ((H').obj X)
  let Y := trivialCoefficients P W
  let Y₀ := trivialCoefficients Q W
  let hY := hasCommonCompactUnit_trivial D hD hDfin hP W
  let hYT := hasCommonCompactUnit_trivialTensor D hD hDfin hP hC T W
    (hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP T)
  let hYU := hasCommonCompactUnit_trivialTensor D hD hDfin hP hC (finiteDualModule hC (U)) W
    (hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP (finiteDualModule hC (U)))
  let hR (K : ModuleCat.{u} ℂ) := hasCommonCompactUnit_trivialTensor D hD hDfin hP hC T K
    (hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP T)
  let A := (bernsteinCommonAdjunction D hD hDfin S hS hSfin r hP hQ
    (tensorCoinvariantAdjunction hC T) hR).ofNatIsoRight (restrictCompactTrivialTensorIso r hB hC T)
  let B := tensorCoinvariantAdjunction hB (restrictCompact r T)
  have hq : A.homEquiv X W ((qT).hom.app X) = B.homEquiv X W (𝟙 W) := by
    change A.homEquiv X W ((A.leftAdjointUniq B).hom.app X) = _
    exact (Adjunction.homEquiv_leftAdjointUniq_hom_app A B X).trans (B.homEquiv_id X).symm
  apply (A.homEquiv X W).injective
  rw [hq]
  symm
  let dX := tensorRightFactorMap hB X (d).hom
  let k := (q).hom.app ((H).obj X) ≫ (coinvariantFunctor Q).map dX
  let g := (coinvariantAdjunction P).homEquiv ((Ind).obj ((H).obj X)) W k
  let g₀ := (coinvariantAdjunction Q).homEquiv ((H').obj X) W (𝟙 W)
  let b := tensorDualAdjunction hC (U)
  let c := tensorDualAdjunction hB (U₀)
  let bV := tensorDualAdjunction hB (V)
  let ft := b.homEquiv ((Ind).obj X) Y ((p).hom.app X ≫ g)
  let C₀ := (restrictCompactTrivialNatIso r hB).app W
  let C_T := (restrictCompactTrivialTensorIso r hB hC T).app W
  let O := (restrictCompactTensorDualIso r hC hB (U)).app Y
  let M := (tensorRight (finiteDualModule hB (U₀)) hB).mapIso C₀
  let I := (Res).mapIso ((tensorRightFactorIso hC (finiteDualModuleBidualIso hC T)).app Y)
  let I₀ := (tensorRightFactorIso hB (finiteDualModuleBidualIso hB (restrictCompact r T))).app Y₀
  let ds := tensorRightFactorMap hB Y₀ (finiteDualModuleMap hB (d).hom)
  let j := tensorRightFactorMap hC Y (finiteDualModuleBidualIso hC T).inv
  have hk : E Y hY ((H).obj X) g ≫ C₀.hom = dX ≫ g₀ := by
    have he : E Y hY ((H).obj X) g ≫ C₀.hom =
        (coinvariantAdjunction Q).homEquiv ((H).obj X) W ((coinvariantFunctor Q).map dX) :=
      bernsteinCoinvariantIso_reciprocity
      D hD hDfin S hS hSfin r hP hQ hB ((H).obj X) W ((coinvariantFunctor Q).map dX)
    have hn : (coinvariantAdjunction Q).homEquiv ((H).obj X) W ((coinvariantFunctor Q).map dX) =
        dX ≫ g₀ := by
      have he := congrArg ((coinvariantAdjunction Q).homEquiv ((H).obj X) W)
        (Category.comp_id ((coinvariantFunctor Q).map dX))
      exact he.symm.trans ((coinvariantAdjunction Q).homEquiv_naturality_left dX (𝟙 W))
    exact he.trans hn
  have ht : E (tensorProduct Y (finiteDualModule hC (U)) hC) hYU X ft ≫ O.hom =
      c.homEquiv X ((Res).obj Y) (E Y hY ((H).obj X) g) :=
    bernsteinHomEquivOfCommonUnit_tensor
      D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (U) X Y hY hYU g
  have ht' := congrArg (fun f ↦ f ≫ O.inv) ht
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at ht'
  have hc : c.homEquiv X ((Res).obj Y) (E Y hY ((H).obj X) g) ≫ M.hom =
      c.homEquiv X Y₀ (dX ≫ g₀) := by
    exact (c.homEquiv_naturality_right _ C₀.hom).symm.trans
      (congrArg (c.homEquiv X Y₀) hk)
  have hv : c.homEquiv X Y₀ (dX ≫ g₀) = bV.homEquiv X Y₀ g₀ ≫ ds := by
    simp only [c, bV, tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    exact tensorDualHomLinearEquiv_precomp_factor hB (d).hom g₀
  have hr := congrArg (fun f ↦ f ≫ M.inv) (hc.trans hv)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hr
  have hfwd : I.hom ≫ O.hom ≫ M.hom = C_T.hom ≫ I₀.hom ≫ ds :=
    restrictCompactTrivialTensorBidual r hC hB T W
  have hi : ds ≫ M.inv ≫ O.inv ≫ I.inv ≫ C_T.hom = I₀.inv := by
    apply (cancel_epi I₀.hom).mp
    apply (cancel_epi C_T.hom).mp
    have he := congrArg (fun f ↦ f ≫ M.inv ≫ O.inv ≫ I.inv ≫ C_T.hom) hfwd
    have hleft : C_T.hom ≫ (I₀.hom ≫ ds ≫ M.inv ≫ O.inv ≫ I.inv ≫ C_T.hom) = C_T.hom := by
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id] using he.symm
    have hright : C_T.hom ≫ (I₀.hom ≫ I₀.inv) = C_T.hom :=
      (congrArg (fun f ↦ C_T.hom ≫ f) I₀.hom_inv_id).trans (Category.comp_id C_T.hom)
    exact hleft.trans hright.symm
  have ha : A.homEquiv X W ((coinvariantFunctor P).map ((p).hom.app X) ≫ k) =
      E (tensorProduct Y T hC) hYT X (ft ≫ j) ≫ C_T.hom := by
    simp only [A, Adjunction.homEquiv_ofNatIsoRight_apply, bernsteinCommonAdjunction,
      Adjunction.mkOfHomEquiv_homEquiv]
    change E (tensorProduct Y T hC) hYT X
      ((tensorCoinvariantAdjunction hC T).homEquiv ((Ind).obj X) W
        ((coinvariantFunctor P).map ((p).hom.app X) ≫ k)) ≫ C_T.hom = _
    rw [tensorCoinvariantAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
      Adjunction.comp_homEquiv]
    change E (tensorProduct Y T hC) hYT X
      (b.homEquiv ((Ind).obj X) Y
        ((coinvariantAdjunction P).homEquiv _ W ((coinvariantFunctor P).map ((p).hom.app X) ≫ k)) ≫ j) ≫
        C_T.hom = _
    rw [Adjunction.homEquiv_naturality_left]
    rfl
  have hp : E (tensorProduct Y T hC) hYT X (ft ≫ j) =
      E (tensorProduct Y (finiteDualModule hC (U)) hC) hYU X ft ≫ (Res).map j :=
    bernsteinHomEquivOfCommonUnit_postcomp
      D hD hDfin S hS hSfin r hP hQ (tensorProduct Y (finiteDualModule hC (U)) hC) hYU X hYT ft j
  have hb : B.homEquiv X W (𝟙 W) = bV.homEquiv X Y₀ g₀ ≫ I₀.inv := by
    dsimp only [B, tensorCoinvariantAdjunction]
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    rfl
  change A.homEquiv X W ((coinvariantFunctor P).map ((p).hom.app X) ≫ k) = _
  calc
    _ = E (tensorProduct Y T hC) hYT X (ft ≫ j) ≫ C_T.hom := ha
    _ = (E (tensorProduct Y (finiteDualModule hC (U)) hC) hYU X ft ≫ (Res).map j) ≫ C_T.hom :=
      congrArg (fun f ↦ f ≫ C_T.hom) hp
    _ = ((c.homEquiv X ((Res).obj Y) (E Y hY ((H).obj X) g) ≫ O.inv) ≫ (Res).map j) ≫ C_T.hom :=
      congrArg (fun f ↦ (f ≫ (Res).map j) ≫ C_T.hom) ht'
    _ = (((bV.homEquiv X Y₀ g₀ ≫ ds ≫ M.inv) ≫ O.inv) ≫ (Res).map j) ≫ C_T.hom :=
      congrArg (fun f ↦ ((f ≫ O.inv) ≫ (Res).map j) ≫ C_T.hom) hr
    _ = bV.homEquiv X Y₀ g₀ ≫ I₀.inv := by
      change (((bV.homEquiv X Y₀ g₀ ≫ ds ≫ M.inv) ≫ O.inv) ≫ I.inv) ≫ C_T.hom = _
      simpa only [Category.assoc] using congrArg (fun f ↦ bV.homEquiv X Y₀ g₀ ≫ f) hi
    _ = B.homEquiv X W (𝟙 W) := hb.symm

set_option backward.isDefEq.respectTransparency false in
/-- The tensor coinvariant factorization holds termwise as an equality of maps of complexes. -/
theorem bernsteinTensorCoinvariantIso_projection_chain
    (J : ChainComplex (Representations.{u} Q) ℕ) :
    ((Functor.mapHomologicalComplexCompIso (qT) (ComplexShape.down ℕ)).app J).hom =
      ((coinvariantFunctor P).mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((NatTrans.mapHomologicalComplex (p).hom (ComplexShape.down ℕ)).app J) ≫
        (NatTrans.mapHomologicalComplex (q).hom (ComplexShape.down ℕ)).app
          (((H).mapHomologicalComplex (ComplexShape.down ℕ)).obj J) ≫
        ((coinvariantFunctor Q).mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((NatTrans.mapHomologicalComplex (tensorRightFactorNatTrans hB (d).hom)
            (ComplexShape.down ℕ)).app J) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact bernsteinTensorCoinvariantIso_projection
    D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T (J.X n)

end ClassicalFPP.PairHecke
