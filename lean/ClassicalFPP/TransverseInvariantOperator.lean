import ClassicalFPP.TopTransverseCochainNaturality
import ClassicalFPP.TopNilradicalInvariantEnveloping
import Mathlib.Algebra.Group.Commute.Hom

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem postcompose_cochain_action
    {W V V' : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (q : V →ₗ[ℂ] V') (b₁ : Module.End ℂ V) (b₂ : Module.End ℂ V')
    (D : Module.End ℂ W) (n : ℕ) (f : Cochain W V n)
    (h : ∀ v, q (b₁ v) = b₂ (q v)) :
    q.compAlternatingMap (cochainAction b₁ D n f) =
      cochainAction b₂ D n (q.compAlternatingMap f) := by
  apply AlternatingMap.ext
  intro w
  simp only [cochainAction, LinearMap.sub_apply, AlternatingMap.sub_apply,
    LinearMap.compAlternatingMapₗ_apply, LinearMap.compAlternatingMap_apply,
    argumentAction_apply, map_sub, map_sum, h]

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => (⋀[ℂ]^R T)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation:max "J" X:arg => Q.nilradicalComplexAtLevi hB X
local notation:max "E" X:arg n:arg => Q.nilradicalCochainEval hB X n
local notation:max "ρ" X:arg => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)
local notation:max "σ" X:arg n:arg => UniversalEnvelopingAlgebra.lift ℂ ((J X).term n).action
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket
local notation:max "d" X:arg n:arg => differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
  (LieAlgebra.ad ℂ N).toLinearMap n
local notation:max "D" X:arg n:arg => differential ((Representations.action X).comp Q.u.incl).toLinearMap
  (LieAlgebra.ad ℂ Q.u).toLinearMap n

variable {X Y : Representations.{u} Q.ambientPair}

/-- The Levi enveloping action in alternating-cochain coordinates. -/
def nilradicalEnvelopingCochainOperator (X : Representations.{u} Q.ambientPair)
    (a : U Q.l) (n : ℕ) : Module.End ℂ (Cochain Q.u X.V n) :=
  (E X n).toLinearMap.comp ((σ X n a).comp (E X n).symm.toLinearMap)

local notation:max "op" X:arg b:arg n:arg => Q.nilradicalEnvelopingCochainOperator hB X b n
local notation:max "ext" X:arg n:arg => Q.extendTransverseCochain hB X n
local notation:max "reindex" a:arg => AlternatingMap.domDomCongrₗ ℂ
  (finCongr (Nat.add_right_comm a 1 R).symm)

theorem nilradicalEnvelopingCochainOperator_differential
    (a : U Q.l) (n : ℕ) (f : Cochain Q.u X.V n) :
    D X n (op X a n f) = op X a (n + 1) (D X n f) := by
  obtain ⟨z, rfl⟩ := (E X n).surjective f
  letI := ((J X).term n).envelopingModule
  letI := ((J X).term (n + 1)).envelopingModule
  have h := (Representations.envelopingLinearMap ((J X).intertwines n)).map_smul a z
  change (J X).d n (σ X n a z) = σ X (n + 1) a ((J X).d n z) at h
  simp only [nilradicalEnvelopingCochainOperator, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← Q.nilradicalCochainEval_d hB X n z, LinearEquiv.symm_apply_apply,
    ← Q.nilradicalCochainEval_d hB X n (σ X n a z)]
  exact congrArg (E X (n + 1)) h

theorem nilradicalEnvelopingCochainOperator_postcompose
    (p : X ⟶ Y) (a : U Q.l) (n : ℕ) (f : Cochain Q.u X.V n) :
    (Representations.linearMap p).compAlternatingMap (op X a n f) =
      op Y a n ((Representations.linearMap p).compAlternatingMap f) := by
  let q := Representations.linearMap p
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing f with
  | «ι» x =>
    have h (Z : Representations.{u} Q.ambientPair) (g : Cochain Q.u Z.V n) :
        op Z (UniversalEnvelopingAlgebra.ι ℂ x) n g =
          cochainAction (Z.action (Q.l.incl x)) ((Q.radicalLeviModule hB).action x) n g := by
      change E Z n (σ Z n (UniversalEnvelopingAlgebra.ι ℂ x) ((E Z n).symm g)) = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, Q.nilradicalCochainEval_action,
        LinearEquiv.apply_symm_apply]
    rw [h, h]
    exact postcompose_cochain_action q (X.action (Q.l.incl x)) (Y.action (Q.l.incl x))
      (W := Q.u) ((Q.radicalLeviModule hB).action x) n f
      ((Representations.morphism_intertwines p).1 (Q.l.incl x))
  | algebraMap c =>
    simp only [nilradicalEnvelopingCochainOperator, LinearMap.comp_apply,
      LinearEquiv.coe_coe, AlgHom.commutes]
    change q.compAlternatingMap (E X n (c • (E X n).symm f)) =
      E Y n (c • (E Y n).symm (q.compAlternatingMap f))
    rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact ((q.compAlternatingMapₗ ℂ).map_smul c f)
  | add a b ha hb =>
    simp only [nilradicalEnvelopingCochainOperator, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_add, LinearMap.add_apply] at ha hb ⊢
    exact ((q.compAlternatingMapₗ ℂ).map_add _ _).trans (congrArg₂ (· + ·) (ha f) (hb f))
  | mul a b ha hb =>
    have h (Z : Representations.{u} Q.ambientPair) (g : Cochain Q.u Z.V n) :
        op Z (a * b) n g = op Z a n (op Z b n g) := by
      simp only [nilradicalEnvelopingCochainOperator, LinearMap.comp_apply, LinearEquiv.coe_coe,
        map_mul, Module.End.mul_apply, LinearEquiv.symm_apply_apply]
    rw [h, h, ha, hb]

section CompactInvariant

set_option maxHeartbeats 2400000

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
  (a : fixedEnvelopingSubalgebra P.adjoint P.preservesBracket)

private def ambientEnvelopingEnd (X : Representations.{u} Q.ambientPair) (z : U 𝔤) :
    Module.End ℂ X.V := (UniversalEnvelopingAlgebra.lift ℂ X.action) z

local notation "Kₗ" => fixedEnvelopingSubalgebra Q.leviPair.adjoint Q.levi_preservesBracket

private def transverseProjectedElement (a : K) : U Q.l := by
  let F : K →ₐ[ℂ] Kₗ := Q.cohomologicalFixedEnvelopingProjection hA hB hconn
  let b : Kₗ := F.toFun a
  exact b.1

local notation "ξ" => transverseProjectedElement (P := P) (Q := Q)
  (hB := hB) (hA := hA) (hconn := hconn) a
local notation:max "A" X:arg => ambientEnvelopingEnd (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) Q X a.1

/-- Difference between the projected Levi action after extension and
the compact-invariant action before extension. -/
def transverseOperatorDifference (a : K) (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    Cochain N (L →ₗ[ℂ] X.V) n →ₗ[ℂ] Cochain Q.u X.V (n + R) := by
  let z : U Q.l := transverseProjectedElement (P := P) (Q := Q)
    (hB := hB) (hA := hA) (hconn := hconn) a
  let extend : Cochain N (L →ₗ[ℂ] X.V) n →ₗ[ℂ] Cochain Q.u X.V (n + R) := ext X n
  let actLevi : Module.End ℂ (Cochain Q.u X.V (n + R)) :=
    Q.nilradicalEnvelopingCochainOperator hB X z (n + R)
  let actAmbient : Module.End ℂ (Cochain Q.u X.V (n + R)) :=
    (ambientEnvelopingEnd (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) Q X a.1).compAlternatingMapₗ ℂ (M := Q.u) (ι := Fin (n + R))
  exact actLevi.comp extend - actAmbient.comp extend

include a in
theorem transverseOperatorDifference_postcompose (p : X ⟶ Y) (n : ℕ)
    (f : Cochain N (L →ₗ[ℂ] X.V) n) :
    (Representations.linearMap p).compAlternatingMap
        (Q.transverseOperatorDifference (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) hB hA hconn a X n f) =
      Q.transverseOperatorDifference (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) hB hA hconn a Y n
        (mixedCochainPostcompose (Representations.linearMap p) n f) := by
  let q := Representations.linearMap p
  let g := mixedCochainPostcompose q n f
  letI := X.envelopingModule
  letI := Y.envelopingModule
  have eq (v : X.V) : q (A X v) = A Y (q v) :=
    (Representations.envelopingLinearMap (Representations.morphism_intertwines p)).map_smul a.1 v
  have hcoeff : q.compAlternatingMap ((A X).compAlternatingMap (ext X n f)) =
      (A Y).compAlternatingMap (q.compAlternatingMap (ext X n f)) :=
    AlternatingMap.ext fun w ↦ eq (ext X n f w)
  have he : q.compAlternatingMap (ext X n f) = ext Y n g :=
    Q.extendTransverseCochain_postcompose hB q n f
  have hL : q.compAlternatingMap (op X ξ (n + R) (ext X n f)) =
      op Y ξ (n + R) (ext Y n g) :=
    (Q.nilradicalEnvelopingCochainOperator_postcompose (X := X) (Y := Y)
      hB p ξ (n + R) (ext X n f)).trans (congrArg (op Y ξ (n + R)) he)
  have hA : q.compAlternatingMap ((A X).compAlternatingMap (ext X n f)) =
      (A Y).compAlternatingMap (ext Y n g) :=
    hcoeff.trans (congrArg (fun c : Cochain Q.u Y.V (n + R) ↦
      (A Y).compAlternatingMap c) he)
  change (q.compAlternatingMapₗ ℂ)
      (op X ξ (n + R) (ext X n f) - (A X).compAlternatingMap (ext X n f)) =
    op Y ξ (n + R) (ext Y n g) - (A Y).compAlternatingMap (ext Y n g)
  exact ((q.compAlternatingMapₗ ℂ (M := Q.u) (ι := Fin (n + R))).map_sub
    (op X ξ (n + R) (ext X n f)) ((A X).compAlternatingMap (ext X n f))).trans
      (congrArg₂ (fun g₁ g₂ : Cochain Q.u Y.V (n + R) ↦ g₁ - g₂) hL hA)

private theorem invariantCoefficient_commutes (X : Representations.{u} Q.ambientPair)
    (x : N) (v : X.V) : ambientEnvelopingEnd (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) Q X a.1 (X.action (Q.u.incl x) v) =
      X.action (Q.u.incl x) (ambientEnvelopingEnd (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) Q X a.1 v) := by
  have hx : Q.u.incl x ∈ P.inclusion.range := P.range_eq_fixed.symm ▸ x.property
  obtain ⟨t, ht⟩ := hx
  have hcomm : Commute a.1 (UniversalEnvelopingAlgebra.ι ℂ (Q.u.incl x)) :=
    (congrArg (fun y : 𝔤 ↦ Commute a.1 (UniversalEnvelopingAlgebra.ι ℂ y)) ht).mp
      (fixedEnveloping_commutes_tangent (P := P) a t).symm
  have h := hcomm.map (UniversalEnvelopingAlgebra.lift ℂ X.action)
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at h
  exact congrArg (fun F : Module.End ℂ X.V ↦ F v) h.eq

theorem transverseOperatorDifference_differential (X : Representations.{u} Q.ambientPair)
    (n : ℕ) (f : Cochain N (L →ₗ[ℂ] X.V) n) :
    reindex n (D X (n + R) (Q.transverseOperatorDifference (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) hB hA hconn a X n f)) =
      Q.transverseOperatorDifference (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) hB hA hconn a X (n + 1) (d X n f) := by
  have he (g : Cochain N (L →ₗ[ℂ] X.V) n) :
      reindex n (D X (n + R) (ext X n g)) = ext X (n + 1) (d X n g) := by
    simpa only [extendTransverseCochain, LinearMap.comp_apply, LinearEquiv.coe_coe,
      AlternatingMap.domDomCongrₗ_apply, Q.nilradicalCochainEval_d] using
      Q.topTransverseCochainExtension_differential hB X n g
  have hι {j k : ℕ} (h : j = k) (g : Cochain Q.u X.V j) :
      (op X ξ j g).domDomCongr (finCongr h) = op X ξ k (g.domDomCongr (finCongr h)) := by
    subst k
    simp
  have hp := Q.compactRadicalDifferential_postcompose (A X)
    (Q.invariantCoefficient_commutes a X) n f
  have hL : reindex n (D X (n + R) (op X ξ (n + R) (ext X n f))) =
      op X ξ (n + 1 + R) (ext X (n + 1) (d X n f)) := by
    calc
      _ = reindex n (op X ξ (n + R + 1) (D X (n + R) (ext X n f))) :=
        congrArg (reindex n) (Q.nilradicalEnvelopingCochainOperator_differential
          (X := X) hB ξ (n + R) (ext X n f))
      _ = op X ξ (n + 1 + R) (reindex n (D X (n + R) (ext X n f))) :=
        hι (Nat.add_right_comm n 1 R).symm (D X (n + R) (ext X n f))
      _ = op X ξ (n + 1 + R) (ext X (n + 1) (d X n f)) :=
        congrArg (op X ξ (n + 1 + R)) (he f)
  have hA : reindex n (D X (n + R) ((A X).compAlternatingMap (ext X n f))) =
      (A X).compAlternatingMap (ext X (n + 1) (d X n f)) := by
    calc
      _ = reindex n (D X (n + R) (ext X n (mixedCochainPostcompose (A X) n f))) :=
        congrArg (fun c : Cochain Q.u X.V (n + R) ↦ reindex n (D X (n + R) c))
          (Q.extendTransverseCochain_postcompose (X := X) (Y := X) hB (A X) n f)
      _ = ext X (n + 1) (d X n (mixedCochainPostcompose (A X) n f)) := he _
      _ = ext X (n + 1) (mixedCochainPostcompose (A X) (n + 1) (d X n f)) :=
        congrArg (ext X (n + 1)) hp.symm
      _ = (A X).compAlternatingMap (ext X (n + 1) (d X n f)) :=
        (Q.extendTransverseCochain_postcompose (X := X) (Y := X)
          hB (A X) (n + 1) (d X n f)).symm
  change reindex n (D X (n + R)
      (op X ξ (n + R) (ext X n f) - (A X).compAlternatingMap (ext X n f))) =
    op X ξ (n + 1 + R) (ext X (n + 1) (d X n f)) -
      (A X).compAlternatingMap (ext X (n + 1) (d X n f))
  have hsub := congrArg (reindex n) ((D X (n + R)).map_sub
    (op X ξ (n + R) (ext X n f)) ((A X).compAlternatingMap (ext X n f)))
  exact hsub.trans (((reindex n).map_sub _ _).trans
    (congrArg₂ (fun g₁ g₂ : Cochain Q.u X.V (n + 1 + R) ↦ g₁ - g₂) hL hA))

end CompactInvariant

end ClassicalFPP.ProperThetaStableParabolic
