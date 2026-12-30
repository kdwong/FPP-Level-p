import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.SectionFourPairCoordinateTransport
import Mathlib.LinearAlgebra.Trace

/-! Transport and reciprocity for the normalized induction used in the quaternionic family. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

attribute [local instance 100] LieRing.ofAssociativeRing

theorem hom_inv_id_of_restriction {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (G : C ⥤ D) {W Y : C} {X : D} (e : G.obj W ≅ X)
    (j : W ⟶ Y) (k : G.obj Y ⟶ X) (p : Y ⟶ W)
    (hG : ∀ a b : W ⟶ W, G.map a = G.map b → a = b)
    (hl : e.inv ≫ G.map j ≫ k = 𝟙 X) (hr : p ≫ j = 𝟙 Y) :
    j ≫ p = 𝟙 W := by
  have hm : G.map j ≫ k = e.hom := by
    apply (cancel_epi e.inv).1
    exact hl.trans e.inv_hom_id.symm
  have hc : G.map (j ≫ p) ≫ G.map j = G.map (𝟙 W) ≫ G.map j := by
    rw [← G.map_comp, ← G.map_comp, Category.assoc, hr, Category.comp_id, Category.id_comp]
  have h := congrArg (fun f ↦ f ≫ k) hc
  simp only [Category.assoc, hm] at h
  exact hG _ _ ((cancel_mono e.hom).1 h)

theorem coordinateLieRestriction_map_injective {A B g h : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
    (r : A →ₐc[ℂ] B) (j : h →ₗ⁅ℂ⁆ g)
    [(SectionFour.coordinateRestrictedPair P r).Presentation]
    (hi : j.comp Q.inclusion = (SectionFour.coordinateRestrictedPair P r).inclusion)
    (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (SectionFour.coordinateRestrictedPair P r).adjoint.coact.comp j.toLinearMap)
    (W : Representations.{0} P) :
    let R := Representations.restrictCompactFunctor (SectionFour.coordinatePairRestriction P r) ⋙
      Representations.restrictLieFunctor j hi ha
    ∀ a b : W ⟶ W, R.map a = R.map b → a = b := by
  intro R a b he
  have hlin := congrArg Representations.linearMap he
  exact Representations.hom_ext hlin

theorem normalizedEvaluation_reciprocity {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L) :
    let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
    let S := (N.parameterFunctor χ hP).obj Z
    let j := N.parabolicData.parabolic.incl
    let r := N.parabolicData.compact.coordinate.toLinearMap
    let ε := N.parameterEvaluation hP χ Z
    Representations.IntertwinesRestriction j r S W ε ∧
      ∀ (X : Representations.{0} P) (f : X.V →ₗ[ℂ] W.V),
        Representations.IntertwinesRestriction j r X W f →
          ∃! F : X.V →ₗ[ℂ] S.V, X.Intertwines S F ∧ ε.comp F = f := by
  unfold OrdinaryInduction.NormalizedData.parameterFunctor
  exact ⟨N.parameterEvaluation_intertwinesRestriction hP χ Z,
    N.parameterEvaluation_existsUnique_lift hP χ Z⟩

theorem trace_eq_of_linearEquiv_intertwines {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (e : V ≃ₗ[ℂ] W) (A : Module.End ℂ V) (B : Module.End ℂ W)
    (h : ∀ x, e (A x) = B (e x)) : LinearMap.trace ℂ V A = LinearMap.trace ℂ W B := by
  have he : e.conj A = B := by
    refine LinearMap.ext fun y ↦ ?_
    exact (h (e.symm y)).trans (congrArg B (e.apply_symm_apply y))
  exact (LinearMap.trace_conj' A e).symm.trans (congrArg (LinearMap.trace ℂ W) he)

theorem normalizedFibre_action_eq {A A' B g g' l : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing A'] [HopfAlgebra ℂ A']
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing g'] [LieAlgebra ℂ g'] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {P' : GKCoordinates A' g'} [P'.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L) (M : OrdinaryInduction.NormalizedData P' L)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (ψ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (v : N.parabolicData.parabolic) (w : M.parabolicData.parabolic)
    (hp : N.parabolicData.projection v = M.parabolicData.projection w)
    (hd : N.halfDensity.differential v = M.halfDensity.differential w)
    (hc : χ.differential v = ψ.differential w) (z : Z.V) :
    (show Z.V from (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action v z) =
      (show Z.V from (pairCharacterTwist ψ (M.inflationFunctor.obj Z)).action w z) := by
  refine (N.parameterFibre_action χ Z v z).trans (Eq.trans ?_
    (M.parameterFibre_action ψ Z w z).symm)
  rw [hp, hd, hc]

theorem corestricted_evaluation_colinear {A B C V W : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (p : A →ₗ[ℂ] B) (q : B →ₗ[ℂ] C) (r : A →ₗ[ℂ] C)
    (x : V →ₗ[ℂ] V ⊗[ℂ] A) (y z : W →ₗ[ℂ] W ⊗[ℂ] C)
    (hs : q.comp p = r) (hy : y = z) (hf : z.comp f = (TensorProduct.map f r).comp x) :
    y.comp f = (TensorProduct.map f q).comp ((TensorProduct.map LinearMap.id p).comp x) := by
  refine LinearMap.ext fun v ↦ ?_
  change y (f v) = TensorProduct.map f q (TensorProduct.map LinearMap.id p (x v))
  rw [hy, TensorProduct.map_map, LinearMap.comp_id, hs]
  exact LinearMap.congr_fun hf v

theorem normalizedEvaluation_lift_after_restriction {A B C g h l : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation] {L : GKCoordinates C l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L) (M : OrdinaryInduction.NormalizedData Q L)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (ψ : PairCharacter M.parabolicData.parabolicPair)
    (Z : Representations.{0} L) (X : Representations.{0} P) (f : X.V →ₗ[ℂ] Z.V)
    (r : A →ₐc[ℂ] B) (j : h →ₗ⁅ℂ⁆ g)
    [(SectionFour.coordinateRestrictedPair P r).Presentation]
    (hi : j.comp Q.inclusion = (SectionFour.coordinateRestrictedPair P r).inclusion)
    (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (SectionFour.coordinateRestrictedPair P r).adjoint.coact.comp j.toLinearMap)
    (p : M.parabolicData.parabolic → N.parabolicData.parabolic)
    (hp : ∀ v, j v.val = (p v).val)
    (hr : M.parabolicData.compact.coordinate.comp r = N.parabolicData.compact.coordinate)
    (hχ : (χ.value : C) = 1) (hψ : (ψ.value : C) = 1)
    (he : ∀ v (z : Z.V),
      (show Z.V from (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action (p v) z) =
      (show Z.V from (pairCharacterTwist ψ (M.inflationFunctor.obj Z)).action v z))
    (hf : Representations.IntertwinesRestriction N.parabolicData.parabolic.incl
      N.parabolicData.compact.coordinate.toLinearMap X
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)) f) :
    let T := Representations.restrictCompactFunctor (SectionFour.coordinatePairRestriction P r) ⋙
      Representations.restrictLieFunctor j hi ha
    ∃ a : T.obj X ⟶ (M.parameterFunctor ψ hQ).obj Z,
      ∀ z : X.V, M.parameterEvaluation hQ ψ Z (Representations.linearMap a z) = f z := by
  intro T
  have ht : Representations.IntertwinesRestriction M.parabolicData.parabolic.incl
      M.parabolicData.compact.coordinate.toLinearMap (T.obj X)
      (pairCharacterTwist ψ (M.inflationFunctor.obj Z)) f := by
    constructor
    · intro v z
      change f (X.action (j v.val) z) = _
      rw [hp v]
      exact (hf.1 (p v) z).trans (he v (f z))
    · let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
      let W' := pairCharacterTwist ψ (M.inflationFunctor.obj Z)
      have hc : W'.coact = W.coact :=
        congrArg (fun d : TauCeti.Comodule ℂ C Z.V ↦ d.coact)
          ((M.parameterFibre_coaction_eq ψ Z hψ).trans
            (N.parameterFibre_coaction_eq χ Z hχ).symm)
      have ht : (T.obj X).coact = (TensorProduct.map LinearMap.id r.toLinearMap).comp X.coact :=
        (Representations.inflate_coact (P := Q) (Q := SectionFour.coordinateRestrictedPair P r)
          j hi ha (Representations.restrictCompact (SectionFour.coordinatePairRestriction P r) X)).trans
          (Representations.restrictCompact_coact (SectionFour.coordinatePairRestriction P r) X)
      rw [ht]
      exact corestricted_evaluation_colinear f r.toLinearMap M.parabolicData.compact.coordinate.toLinearMap
        N.parabolicData.compact.coordinate.toLinearMap X.coact W'.coact W.coact
        (congrArg (fun a : A →ₐc[ℂ] C ↦ a.toLinearMap) hr) hc hf.2
  refine ((normalizedEvaluation_reciprocity M hQ ψ Z).2 (T.obj X) f ht).exists.elim fun a h ↦ ?_
  exact ⟨Representations.ofMap a h.1, LinearMap.congr_fun h.2⟩

theorem normalizedInduction_endomorphism_eq_id {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L) :
    let U := (N.parameterFunctor χ hP).obj Z
    let ε := N.parameterEvaluation hP χ Z
    ∀ b : U ⟶ U, (∀ z : U.V, ε (Representations.linearMap b z) = ε z) → b = 𝟙 U := by
  intro U ε b hb
  have hv := normalizedEvaluation_reciprocity N hP χ Z
  apply Representations.hom_ext
  exact (hv.2 U ε hv.1).unique
    ⟨Representations.morphism_intertwines b, LinearMap.ext hb⟩
    ⟨Representations.intertwines_id U, LinearMap.comp_id _⟩

end ClassicalFPP.SectionFive
