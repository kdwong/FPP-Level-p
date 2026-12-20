import ClassicalFPP.LieInductionExact
import ClassicalFPP.PairRestrictedDualRestriction
import ClassicalFPP.RightDerivedProjection
import ClassicalFPP.ZuckermanDerived
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

open PairModule

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) {P : AlgebraicPair C g} {Q : AlgebraicPair B g}
  {P₀ : AlgebraicPair C H} {Q₀ : AlgebraicPair B H}
  (r : AlgebraicPair.CompactRestriction P Q) (s : AlgebraicPair.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (dp : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆)
  (dq : letI := Q.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅Q.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "I" => lieInductionFunctor H P P₀ hP hp ip dp
local notation "I₀" => lieInductionFunctor H Q Q₀ hQ hq iq dq
local notation "R" => restrictCompactFunctor r
local notation "R₀" => restrictCompactFunctor s

private theorem envelopingCompact_atPoint (p : B →ₐ[ℂ] ℂ) (a : U) :
    atPoint p (EnvelopingCoaction.comodule Q.adjoint hQ) a =
      atPoint (p.comp r.coordinate.toAlgHom) (EnvelopingCoaction.comodule P.adjoint hP) a := by
  change LinearMap.tensorComponent p.toLinearMap (EnvelopingCoaction.algebraMap Q.adjoint hQ a) =
    LinearMap.tensorComponent (p.comp r.coordinate.toAlgHom).toLinearMap
      (EnvelopingCoaction.algebraMap P.adjoint hP a)
  rw [r.enveloping_adjoint hP hQ a]
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap _) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

include hrs in
set_option maxHeartbeats 850000 in
private theorem induction_restriction_atPoint (Z : PairModule.{u} P₀)
    (p : B →ₐ[ℂ] ℂ) (x : ((I ⋙ R).obj Z).V) :
    atPoint p ((I ⋙ R).obj Z).coaction x = atPoint p ((R₀ ⋙ I₀).obj Z).coaction x := by
  let Z₀ := restrictCompact s Z
  let e := p.comp r.coordinate.toAlgHom
  let c₁ := EnvelopingCoaction.comodule P.adjoint hP
  let c₂ := EnvelopingCoaction.comodule Q.adjoint hQ
  let _ := c₁
  let _ := c₂
  let _ := Z.coaction
  let _ := Z₀.coaction
  let _ := tensor ℂ C U Z.V
  let _ := tensor ℂ B U Z₀.V
  let _ : TauCeti.Comodule ℂ C (compactLieInducedModule H Z.action) :=
    pairCoaction H P P₀ Z hP hp
  let _ : TauCeti.Comodule ℂ B (compactLieInducedModule H Z₀.action) :=
    pairCoaction H Q Q₀ Z₀ hQ hq
  let q₁ := quotientHom H Z.action P.adjoint hP P₀.adjoint Z.coaction hp
    (inducing_covariance H P₀ Z)
  let q₂ := quotientHom H Z₀.action Q.adjoint hQ Q₀.adjoint Z₀.coaction hq
    (inducing_covariance H Q₀ Z₀)
  let π := (compactLieInductionRelations H Z.action).mkQ.restrictScalars ℂ
  have hv : atPoint p Z₀.coaction = atPoint e Z.coaction := by
    apply LinearMap.ext
    intro v
    exact (restrictCompact_atPoint s Z p v).trans
      (congrArg (fun q : C →ₐ[ℂ] ℂ ↦ atPoint q Z.coaction v)
        (congrArg (fun c ↦ p.comp c) hrs.symm))
  have h : (atPoint p ((I ⋙ R).obj Z).coaction).comp π =
      (atPoint p ((R₀ ⋙ I₀).obj Z).coaction).comp π := by
    apply TensorProduct.ext'
    intro a v
    have h₁ := atPoint_natural e q₁.toLinearMap q₁.map_coact (a ⊗ₜ[ℂ] v)
    have h₂ := atPoint_natural p q₂.toLinearMap q₂.map_coact (a ⊗ₜ[ℂ] v)
    change atPoint e ((I).obj Z).coaction (π (a ⊗ₜ[ℂ] v)) =
      π (atPoint e (tensor ℂ C U Z.V) (a ⊗ₜ[ℂ] v)) at h₁
    change atPoint p ((R₀ ⋙ I₀).obj Z).coaction (π (a ⊗ₜ[ℂ] v)) =
      π (atPoint p (tensor ℂ B U Z₀.V) (a ⊗ₜ[ℂ] v)) at h₂
    change atPoint p (restrictCompact r ((I).obj Z)).coaction (π (a ⊗ₜ[ℂ] v)) =
      atPoint p ((R₀ ⋙ I₀).obj Z).coaction (π (a ⊗ₜ[ℂ] v))
    have h₀ := restrictCompact_atPoint r ((I).obj Z) p (π (a ⊗ₜ[ℂ] v))
    have hT := congrArg₂ (fun (q : U) (z : Z.V) ↦ q ⊗ₜ[ℂ] z)
      (envelopingCompact_atPoint r hP hQ p a).symm (LinearMap.congr_fun hv v).symm
    exact h₀.trans (h₁.trans ((congrArg π (atPoint_tensor e c₁ Z.coaction a v)).trans
      ((congrArg π hT).trans ((congrArg π (atPoint_tensor p c₂ Z₀.coaction a v)).symm.trans h₂.symm))))
  obtain ⟨w, rfl⟩ := (compactLieInductionRelations H Z.action).mkQ_surjective x
  exact LinearMap.congr_fun h w

set_option maxHeartbeats 700000 in
private def inductionCompactRestrictionIsoApp (Z : PairModule.{u} P₀) :
    (I ⋙ R).obj Z ≅ (R₀ ⋙ I₀).obj Z := by
  let X := (I ⋙ R).obj Z
  let Y := (R₀ ⋙ I₀).obj Z
  have h : X.coact = Y.coact := by
    apply LinearMap.ext
    intro x
    apply tensor_eq_of_algebraicPoints hB
    intro p
    exact induction_restriction_atPoint H r s hrs hP hQ hp hq ip iq dp dq Z p x
  have hId : TensorProduct.map (LinearMap.id : X.V →ₗ[ℂ] X.V)
      (LinearMap.id : B →ₗ[ℂ] B) = LinearMap.id := TensorProduct.map_id
  have hXY : X.Intertwines Y LinearMap.id := by
    refine ⟨fun _ _ ↦ rfl, ?_⟩
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun h.symm x).trans
      (LinearMap.congr_fun hId (X.coact x)).symm
  have hYX : Y.Intertwines X LinearMap.id := by
    refine ⟨fun _ _ ↦ rfl, ?_⟩
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun h x).trans
      (LinearMap.congr_fun hId (Y.coact x)).symm
  exact ⟨ofMap LinearMap.id hXY, ofMap LinearMap.id hYX, hom_ext rfl, hom_ext rfl⟩

local notation "E" => inductionCompactRestrictionIsoApp H r s hrs hB hP hQ hp hq ip iq dp dq

set_option maxHeartbeats 750000 in
/-- Enveloping induction at fixed group commutes with compact restriction. -/
def lieInductionCompactRestrictionIso : I ⋙ R ≅ R₀ ⋙ I₀ := by
  refine NatIso.ofComponents E ?_
  intro X Y f
  apply (cancel_epi (E X).inv).mp
  apply pairInduced_hom_ext H Q Q₀ ((R₀).obj X) hQ hq iq dq ((R₀ ⋙ I₀).obj Y)
  intro x
  exact (lieInduction_map_generator H P P₀ hP hp ip dp f x).trans
    (lieInduction_map_generator H Q Q₀ hQ hq iq dq ((R₀).map f) x).symm

variable (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "Γ₀" => zuckermanFunctor (Q := Q₀) hP₀ s.coordinate.toCoalgHom.toLinearMap

set_option maxHeartbeats 700000 in
/-- Restriction of the Lie algebra action commutes with ordinary Zuckerman induction. -/
def zuckermanLieRestrictionIso : Γ ⋙ L ≅ L₀ ⋙ Γ₀ := by
  let a := (lieInductionAdjunction H P P₀ hP hp ip dp).comp
    (restrictCompactZuckermanAdjunction r hP)
  let b := (restrictCompactZuckermanAdjunction s hP₀).comp
    (lieInductionAdjunction H Q Q₀ hQ hq iq dq)
  let e := lieInductionCompactRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq
  exact (a.ofNatIsoLeft e).rightAdjointUniq b

set_option maxHeartbeats 1350000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Lie-restriction comparison carries the compact Zuckerman
counit to the ambient counit on the common underlying vector spaces. -/
theorem zuckermanLieRestrictionIso_counit (Y : PairModule.{u} Q) (v : ((Γ).obj Y).V) :
    linearMap ((restrictCompactZuckermanAdjunction s hP₀).counit.app ((L₀).obj Y))
        (linearMap ((zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀).hom.app Y) v) =
      linearMap ((restrictCompactZuckermanAdjunction r hP).counit.app Y) v := by
  let X := (L).obj ((Γ).obj Y)
  let Z := (R₀).obj X
  let aI := lieInductionAdjunction H P P₀ hP hp ip dp
  let aR := restrictCompactZuckermanAdjunction r hP
  let bI := lieInductionAdjunction H Q Q₀ hQ hq iq dq
  let bR := restrictCompactZuckermanAdjunction s hP₀
  let e := lieInductionCompactRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq
  let A := (aI.comp aR).ofNatIsoLeft e
  let B := bR.comp bI
  let θ := (zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀).hom.app Y
  let f := (bR.homEquiv X ((L₀).obj Y)).symm θ
  let g := (aI.homEquiv X ((Γ).obj Y)).symm (𝟙 X)
  have hc := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app A B Y
  rw [← Adjunction.homEquiv_symm_id A Y] at hc
  dsimp only [A, B] at hc
  rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv,
    Adjunction.comp_homEquiv] at hc
  have h : (bI.homEquiv Z Y).symm f =
      e.inv.app X ≫ (aR.homEquiv ((I).obj X) Y).symm g := hc
  have hf : linearMap ((bI.homEquiv Z Y).symm f) (compactLieInducedGenerator H Z.action v) =
      linearMap f v := by
    have hb : bI.homEquiv = lieInducedHomEquiv H Q Q₀ hQ hq iq dq := by
      dsimp only [bI, lieInductionAdjunction]
      exact Adjunction.mkOfHomEquiv_homEquiv _
    rw [hb]
    have he := (lieInducedHomEquiv H Q Q₀ hQ hq iq dq Z Y).apply_symm_apply f
    exact congrArg (fun k : Z ⟶ (L₀).obj Y ↦ linearMap k v) he
  have hg : linearMap g (compactLieInducedGenerator H X.action v) = v := by
    have ha : aI.homEquiv = lieInducedHomEquiv H P P₀ hP hp ip dp := by
      dsimp only [aI, lieInductionAdjunction]
      exact Adjunction.mkOfHomEquiv_homEquiv _
    change linearMap ((aI.homEquiv X ((Γ).obj Y)).symm (𝟙 X))
        (compactLieInducedGenerator H X.action v) = v
    rw [ha]
    have he := (lieInducedHomEquiv H P P₀ hP hp ip dp X ((Γ).obj Y)).apply_symm_apply (𝟙 X)
    exact congrArg (fun k : X ⟶ X ↦ linearMap k v) he
  have hv := congrArg (fun k : (I₀).obj Z ⟶ Y ↦
    linearMap k (compactLieInducedGenerator H Z.action v)) h
  rw [hf] at hv
  have hε : (aR.homEquiv ((I).obj X) Y).symm g = (R).map g ≫ aR.counit.app Y :=
    aR.homEquiv_counit _ _ _
  rw [hε] at hv
  change linearMap f v =
    linearMap (aR.counit.app Y) (linearMap g (compactLieInducedGenerator H X.action v)) at hv
  rw [hg] at hv
  exact hv

set_option maxHeartbeats 400000 in
/-- Under the ordinary Lie-restriction comparison, the compact adjunction
evaluates to the ambient adjunction on the common underlying vector spaces. -/
theorem zuckermanLieRestrictionIso_homEquiv_symm
    (W : PairModule.{u} P) (Y : PairModule.{u} Q) (f : W ⟶ (Γ).obj Y) :
    linearMap (((restrictCompactZuckermanAdjunction s hP₀).homEquiv ((L).obj W) ((L₀).obj Y)).symm
      ((L).map f ≫ (zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀).hom.app Y)) =
    linearMap (((restrictCompactZuckermanAdjunction r hP).homEquiv W Y).symm f) := by
  apply LinearMap.ext
  intro v
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact zuckermanLieRestrictionIso_counit H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ Y
    (linearMap f v)

set_option maxHeartbeats 850000 in
/-- Lie restriction commutes with right derived Zuckerman induction in every degree. -/
def zuckermanDerivedLieRestrictionIso
    (hQ₀ : EnvelopingCoaction.PreservesBracket Q₀.adjoint) (n : ℕ) :
    zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n ⋙ L ≅
      L₀ ⋙ zuckermanDerived hP₀ hQ₀ s.coordinate.toCoalgHom.toLinearMap n := by
  letI : EnoughInjectives (PairModule.{u} Q) := enoughInjectives hQ
  letI : EnoughInjectives (PairModule.{u} Q₀) := enoughInjectives hQ₀
  letI : (L).PreservesHomology := restrictLie_preservesHomology H P P₀ hP hp ip dp
  letI : (L₀).PreservesHomology := restrictLie_preservesHomology H Q Q₀ hQ hq iq dq
  letI : (L₀).PreservesInjectiveObjects := restrictLie_preservesInjectiveObjects H Q Q₀ hQ hq iq dq
  exact RightDerived.projectionIso Γ L L₀
    (zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀) n

end ClassicalFPP.RationalInduction

