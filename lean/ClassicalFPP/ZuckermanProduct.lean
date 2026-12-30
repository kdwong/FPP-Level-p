import Lean.Parser.Extension
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.Assert
import ClassicalFPP.ZuckermanProductFunctor
import ClassicalFPP.ZuckermanProductExterior

/-! Algebraic Zuckerman induction when only the first compact factor changes. -/

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local implicit_reducible] inflate restrictCompact restrictLieFunctor
attribute [local implicit_reducible] zuckermanFunctor productPairTensorRight

universe u

variable {A B C g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing C] [HopfAlgebra ℝ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) g} [Q.Presentation]
  (T : GKCoordinates (ℂ ⊗[ℝ] C) h) [T.Presentation] (r : GKCoordinates.CompactRestriction P Q)

local notation "PP" => productPairCoordinates P T
local notation "QQ" => productPairCoordinates Q T
local notation "rr" => productPairCoordinates_restrictFirst P T r

section RestrictExteriorLie

variable {h₀ : Type u} [LieRing h₀] [LieAlgebra ℂ h₀]
  (T₀ : GKCoordinates (ℂ ⊗[ℝ] C) h₀) [T₀.Presentation] (j : h₀ →ₗ⁅ℂ⁆ h)
  (hi : j.comp T₀.inclusion = T.inclusion)
  (ha : (j.toLinearMap.rTensor (ℂ ⊗[ℝ] C)).comp T₀.adjoint.coact =
    T.adjoint.coact.comp j.toLinearMap)
  (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))

local notation "jProd" => (LieHom.id : g →ₗ⁅ℂ⁆ g).prodMap j

attribute [local implicit_reducible] restrictExteriorLie

/-- The derived product comparison for a fixed admissible exterior
module. The restriction to the full compact exterior Lie algebra is
performed on both pairs using the original compact coordinate maps. -/
def zuckermanDerivedProductCompactIsoObj
    (hj : Function.Injective j) (hT₀ : Function.Surjective T₀.inclusion)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] C))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] C))
    (integral : WithConv ((ℂ ⊗[ℝ] C) →ₗ[ℂ] ℂ))
    (hInt : CompactHecke.IsLeftIntegral integral) (hone : integral (1 : ℂ ⊗[ℝ] C) = 1)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hPP : EnvelopingCoaction.PreservesBracket (PP).adjoint)
    (hQQ : EnvelopingCoaction.PreservesBracket (QQ).adjoint)
    (dp : ∀ (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] C))) (x : g × h),
      LinearMap.tensorComponent (tangentFunctional _ D) ((PP).adjoint.coact x) = ⁅(PP).inclusion D, x⁆)
    (dq : ∀ (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (B ⊗[ℝ] C))) (x : g × h),
      LinearMap.tensorComponent (tangentFunctional _ D) ((QQ).adjoint.coact x) = ⁅(QQ).inclusion D, x⁆)
    (N : Representations.{u} T) (hN : HasFiniteMultiplicities N.coaction)
    (Y : Representations.{u} Q) (n : ℕ) :
    productPairTensor P T hAc ((zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n).obj Y) N ≅
      (zuckermanDerived hPP hQQ (rr).coordinate.toCoalgHom.toLinearMap n).obj
        (productPairTensor Q T hBc Y N) := by
  let _ : Module.Free ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] C)) := Module.Free.of_divisionRing ..
  let _ : Module.Flat ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] C)) := Module.Flat.of_free
  let _ : Module.Free ℂ (ℂ ⊗[ℝ] (B ⊗[ℝ] C)) := Module.Free.of_divisionRing ..
  let _ : Module.Flat ℂ (ℂ ⊗[ℝ] (B ⊗[ℝ] C)) := Module.Flat.of_free
  let k := (jProd)
  have hk : Function.Injective k := fun x y he ↦
    Prod.ext (congrArg (Prod.fst : g × h → g) he)
      (hj (congrArg (Prod.snd : g × h → h) he))
  let H := k.range
  let P₀ := productPairCoordinates P T₀
  let Q₀ := productPairCoordinates Q T₀
  let PH := RationalInduction.lieRangePair (A := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) k hk P₀
  let QH := RationalInduction.lieRangePair (A := ℂ ⊗[ℝ] (B ⊗[ℝ] C)) k hk Q₀
  let s := RationalInduction.lieRangeCompactRestriction
    (A := ℂ ⊗[ℝ] (A ⊗[ℝ] C)) (B := ℂ ⊗[ℝ] (B ⊗[ℝ] C))
    k hk (productPairCoordinates_restrictFirst P T₀ r)
  have iP := restrictExteriorLie_inclusion (P := P) T T₀ j hi
  have iQ := restrictExteriorLie_inclusion (P := Q) T T₀ j hi
  have aP := restrictExteriorLie_adjoint (P := P) T T₀ j ha hAc
  have aQ := restrictExteriorLie_adjoint (P := Q) T T₀ j ha hBc
  run_tac do
    let applyRangeProof (name : Lean.Name) (prefixSource : String) (hypothesis : Lean.Name) :
        Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
      let prefixSyntax ← match Lean.Parser.runParserCategory (← Lean.getEnv) `term prefixSource with
        | .ok stx => pure stx
        | .error message => throwError message
      let comparison ← Lean.Elab.Tactic.elabTerm prefixSyntax none
      let hypothesisTerm := (← Lean.Meta.getLocalDeclFromUserName hypothesis).toExpr
      let (_, goal) ← (← Lean.Elab.Tactic.getMainGoal).note name (Lean.mkApp comparison hypothesisTerm)
      Lean.Elab.Tactic.replaceMainGoal [goal]
    applyRangeProof `ihP
      "RationalInduction.lieRangePair_inclusion (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real A C)) (P := productPairCoordinates P T) (P₀ := P₀) k hk" `iP
    applyRangeProof `ihQ
      "RationalInduction.lieRangePair_inclusion (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real B C)) (P := productPairCoordinates Q T) (P₀ := Q₀) k hk" `iQ
    applyRangeProof `ahP
      "RationalInduction.lieRangePair_adjoint (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real A C)) (P := productPairCoordinates P T) (P₀ := P₀) k hk" `aP
    applyRangeProof `ahQ
      "RationalInduction.lieRangePair_adjoint (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real B C)) (P := productPairCoordinates Q T) (P₀ := Q₀) k hk" `aQ
  let R := restrictLieFunctor (P := PP) (Q := PH) H.incl ihP ahP
  let S := restrictLieFunctor (P := QQ) (Q := QH) H.incl ihQ ahQ
  have hPH : EnvelopingCoaction.PreservesBracket PH.adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective PH.adjoint (PP).adjoint
      hPP H.incl Subtype.val_injective ahP
  have hQH : EnvelopingCoaction.PreservesBracket QH.adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective QH.adjoint (QQ).adjoint
      hQQ H.incl Subtype.val_injective ahQ
  letI : R.PreservesHomology := RationalInduction.restrictLie_preservesHomology H (PP) PH hPP ahP ihP dp
  letI : S.PreservesHomology := RationalInduction.restrictLie_preservesHomology H (QQ) QH hQQ ahQ ihQ dq
  letI : S.PreservesInjectiveObjects :=
    RationalInduction.restrictLie_preservesInjectiveObjects H (QQ) QH hQQ ahQ ihQ dq
  letI := productPairTensorRight_restrictExteriorLie_preservesInjectiveObjects (P := Q)
    T T₀ j hi ha hBc hB hC hred integral hInt hone hT₀ N hN
  letI : (productPairTensorRight Q T hBc N ⋙ S).PreservesInjectiveObjects := {
    injective_obj {I} hI := by
      letI : Injective I := hI
      let V := productPairTensor Q T hBc I N
      change Injective (S.obj V)
      have hR : Injective ((restrictLieFunctor (P := QQ) (Q := Q₀) k iQ aQ).obj V) :=
        Functor.PreservesInjectiveObjects.injective_obj
          (F := productPairTensorRight Q T hBc N ⋙ restrictExteriorLie T T₀ j hi ha hBc) hI
      let E := RationalInduction.lieRangePairEquivalence (A := ℂ ⊗[ℝ] (B ⊗[ℝ] C)) k hk Q₀ hBc
      have hE := Functor.PreservesInjectiveObjects.injective_obj (F := E.inverse) hR
      run_tac Lean.Elab.Tactic.withMainContext do
        let prefixSyntax ← match Lean.Parser.runParserCategory (← Lean.getEnv) `term
            "RationalInduction.restrictLieRangeObjIso (g := Prod g h) (h := Prod g h₀) (A := TensorProduct Real Complex (TensorProduct Real B C)) (P := productPairCoordinates Q T) (P₀ := Q₀) k hk" with
          | .ok stx => pure stx
          | .error message => throwError message
        let comparisonHead ← Lean.Elab.Tactic.elabTerm prefixSyntax none
        let args ← #[`iQ, `aQ, `hBc, `V].mapM fun name => do
          pure (← Lean.Meta.getLocalDeclFromUserName name).toExpr
        let (_, goal) ← (← Lean.Elab.Tactic.getMainGoal).note `rangeIso
          (Lean.mkAppN comparisonHead args)
        Lean.Elab.Tactic.replaceMainGoal [goal]
        Lean.Elab.Tactic.withMainContext do
          let rangeIso := (← Lean.Meta.getLocalDeclFromUserName `rangeIso).toExpr
          let reverse ← Lean.Meta.mkAppM ``CategoryTheory.Iso.symm #[rangeIso]
          let transfer ← Lean.Meta.mkAppM ``CategoryTheory.Injective.of_iso #[reverse]
          let hE := (← Lean.Meta.getLocalDeclFromUserName `hE).toExpr
          Lean.Elab.Tactic.closeMainGoal `exact (Lean.mkApp transfer hE)
  }
  let ξ := RationalInduction.zuckermanLieRestrictionIso H (rr) s rfl hBc hPP hQQ ahP ahQ ihP ihQ dp dq hPH
  exact zuckermanDerivedProductIsoObj T r hA hB hAc hBc hP hQ hPP hQQ N R S ξ Y n

end RestrictExteriorLie

section CompactPairEquivalence

variable {A B A' B' g g' : Type u}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing A'] [HopfAlgebra ℂ A'] [CommRing B'] [HopfAlgebra ℂ B']
  [LieRing g] [LieAlgebra ℂ g] [LieRing g'] [LieAlgebra ℂ g']
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P' : GKCoordinates A' g'} [P'.Presentation] {Q' : GKCoordinates B' g'} [Q'.Presentation]

/-- Changing the coordinates of both pairs in a compact restriction
square commutes with every right derived Zuckerman functor. -/
def zuckermanDerivedIsoOfPairEquivalences
    (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P' Q')
    (F : Representations.{u} P ≌ Representations.{u} P')
    (T : Representations.{u} Q ≌ Representations.{u} Q')
    (hr : F.functor ⋙ restrictCompactFunctor s ≅ restrictCompactFunctor r ⋙ T.functor)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
    (hQ' : EnvelopingCoaction.PreservesBracket Q'.adjoint) (n : ℕ) :
    zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n ⋙ F.functor ≅
      T.functor ⋙ zuckermanDerived hP' hQ' s.coordinate.toCoalgHom.toLinearMap n := by
  letI := enoughInjectives hQ
  letI := enoughInjectives hQ'
  letI : F.functor.Additive := F.functor.additive_of_preserves_binary_products
  letI : T.functor.Additive := T.functor.additive_of_preserves_binary_products
  letI : F.functor.PreservesHomology := F.functor.preservesHomology_of_preservesEpis_and_kernels
  letI : T.functor.PreservesHomology := T.functor.preservesHomology_of_preservesEpis_and_kernels
  let L := restrictCompactFunctor r
  let L' := restrictCompactFunctor s
  let h : F.inverse ⋙ L ≅ L' ⋙ T.inverse := calc
    F.inverse ⋙ L ≅ (F.inverse ⋙ L) ⋙ 𝟭 (Representations Q) :=
      (Functor.rightUnitor (F.inverse ⋙ L)).symm
    _ ≅ (F.inverse ⋙ L) ⋙ (T.functor ⋙ T.inverse) :=
      Functor.isoWhiskerLeft (F.inverse ⋙ L) T.unitIso
    _ ≅ ((F.inverse ⋙ L) ⋙ T.functor) ⋙ T.inverse :=
      (Functor.associator (F.inverse ⋙ L) T.functor T.inverse).symm
    _ ≅ (F.inverse ⋙ (L ⋙ T.functor)) ⋙ T.inverse :=
      Functor.isoWhiskerRight (Functor.associator F.inverse L T.functor) T.inverse
    _ ≅ (F.inverse ⋙ (F.functor ⋙ L')) ⋙ T.inverse :=
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft F.inverse hr.symm) T.inverse
    _ ≅ ((F.inverse ⋙ F.functor) ⋙ L') ⋙ T.inverse :=
      Functor.isoWhiskerRight (Functor.associator F.inverse F.functor L').symm T.inverse
    _ ≅ (𝟭 (Representations P') ⋙ L') ⋙ T.inverse :=
      Functor.isoWhiskerRight (Functor.isoWhiskerRight F.counitIso L') T.inverse
    _ ≅ L' ⋙ T.inverse := Functor.isoWhiskerRight (Functor.leftUnitor L') T.inverse
  let a := F.symm.toAdjunction.comp (restrictCompactZuckermanAdjunction r hP)
  let b := (restrictCompactZuckermanAdjunction s hP').comp T.symm.toAdjunction
  exact RightDerived.projectionIso _ F.functor T.functor ((a.ofNatIsoLeft h).rightAdjointUniq b) n

end CompactPairEquivalence

end ClassicalFPP.Representations
