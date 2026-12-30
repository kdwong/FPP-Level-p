import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import ClassicalFPP.OrdinaryInductionKernelTrace
import ClassicalFPP.SectionFiveQuaternionicCoordinateComparison

noncomputable section
open CategoryTheory LieAlgebra Representation
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 4000000 in
/-- An isomorphism of the ambient pairs carrying one parabolic to the other
and respecting the Levi projections, compact coordinates, half densities and
inducing characters identifies the two normalized inductions over their
common coefficient module. The resulting isomorphism preserves evaluation. -/
theorem normalizedCoordinateRestriction_iso {A B C g h l : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates A g) [P.Presentation] (Q : GKCoordinates B h) [Q.Presentation] {L : GKCoordinates C l} [L.Presentation]
    (φ : A →ₐc[ℂ] B) (ψ : B →ₐc[ℂ] A) (e : g ≃ₗ⁅ℂ⁆ h)
    [(coordinateRestrictedPair P φ).Presentation] [(coordinateRestrictedPair Q ψ).Presentation]
    (hi : e.symm.toLieHom.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion)
    (ha : (e.symm.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P φ).adjoint.coact.comp e.symm.toLinearMap)
    (hj : e.toLieHom.comp P.inclusion = (coordinateRestrictedPair Q ψ).inclusion)
    (hb : (e.toLinearMap.rTensor A).comp P.adjoint.coact =
      (coordinateRestrictedPair Q ψ).adjoint.coact.comp e.toLinearMap)
    (hψφ : ψ.comp φ = BialgHom.id ℂ A) (hφψ : φ.comp ψ = BialgHom.id ℂ B)
    (N : OrdinaryInduction.NormalizedData P L) (M : OrdinaryInduction.NormalizedData Q L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (ξ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (E : N.parabolicData.parabolic ≃ₗ⁅ℂ⁆ M.parabolicData.parabolic)
    (hp : ∀ v : N.parabolicData.parabolic, e v.val = (E v).val)
    (hr : M.parabolicData.compact.coordinate.comp φ = N.parabolicData.compact.coordinate)
    (hχ : (χ.value : C) = 1) (hξ : (ξ.value : C) = 1)
    (hproj : ∀ v, N.parabolicData.projection v = M.parabolicData.projection (E v))
    (hd : ∀ v, N.halfDensity.differential v = M.halfDensity.differential (E v))
    (hc : ∀ v, χ.differential v = ξ.differential (E v)) :
    let T := Representations.restrictCompactFunctor (coordinatePairRestriction P φ) ⋙
      Representations.restrictLieFunctor e.symm.toLieHom hi ha
    let X := (N.parameterFunctor χ hP).obj Z
    let Y := (M.parameterFunctor ξ hQ).obj Z
    ∃ a : T.obj X ≅ Y, ∀ z : X.V,
      M.parameterEvaluation hQ ξ Z (Representations.linearMap a.hom z) =
        N.parameterEvaluation hP χ Z z := by
  intro T X Y
  have hp' (v : M.parabolicData.parabolic) : e.symm v.val = (E.symm v).val := by
    apply e.injective
    exact (e.apply_symm_apply v.val).trans (((hp (E.symm v)).trans
      (congrArg (fun w : M.parabolicData.parabolic ↦ w.val) (E.apply_symm_apply v))).symm)
  have hr' : N.parabolicData.compact.coordinate.comp ψ = M.parabolicData.compact.coordinate := by
    rw [← hr, BialgHom.comp_assoc, hφψ, BialgHom.comp_id]
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  let W' := pairCharacterTwist ξ (M.inflationFunctor.obj Z)
  have he (v : N.parabolicData.parabolic) (z : Z.V) :
      (show Z.V from W'.action (E v) z) = (show Z.V from W.action v z) :=
    normalizedFibre_action_eq M N ξ χ Z (E v) v
      (hproj v).symm (hd v).symm (hc v).symm z
  have hf := normalizedEvaluation_lift_after_restriction N M hQ χ ξ Z X
    (N.parameterEvaluation hP χ Z) φ e.symm.toLieHom hi ha E.symm hp' hr hχ hξ
    (fun v z ↦ (he (E.symm v) z).symm.trans
      (congrArg (fun w ↦ W'.action w z) (E.apply_symm_apply v)))
    (normalizedEvaluation_reciprocity N hP χ Z).1
  have hg := normalizedEvaluation_lift_after_restriction M N hP ξ χ Z Y
    (M.parameterEvaluation hQ ξ Z) ψ e.toLieHom hj hb E hp hr' hξ hχ he
    (normalizedEvaluation_reciprocity M hQ ξ Z).1
  exact coordinateRestriction_lift_iso P Q φ ψ e.symm.toLieHom e.toLieHom hi ha hj hb
    hψφ hφψ e.symm_apply_apply e.apply_symm_apply X Y
    (N.parameterEvaluation hP χ Z) (M.parameterEvaluation hQ ξ Z)
    (normalizedInduction_endomorphism_eq_id N hP χ Z)
    (normalizedInduction_endomorphism_eq_id M hQ ξ Z) hf hg

set_option maxHeartbeats 5000000 in
/-- Two realizations of a coarse Levi with the same ambient inclusion
and the same fine parabolic yield isomorphic zero-parameter inductions.
The isomorphism commutes with evaluation on the original coefficient. -/
theorem coarseStage_zero_iso {A B C H g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [CommRing H] [HopfAlgebra ℂ H]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {R : GKCoordinates H g} [R.Presentation] {p q f : LieSubalgebra ℂ g}
    {P : GKCoordinates A p} [P.Presentation] {Q : GKCoordinates B q} [Q.Presentation] {L : GKCoordinates C f} [L.Presentation]
    {N : OrdinaryInduction.NormalizedData R P} {M : OrdinaryInduction.NormalizedData R Q}
    {F : OrdinaryInduction.NormalizedData R L}
    (D : OrdinaryKnappSteinCoarseStage R p f P L N F)
    (D' : OrdinaryKnappSteinCoarseStage R q f Q L M F)
    (φ : A →ₐc[ℂ] B) (ψ : B →ₐc[ℂ] A) (e : p ≃ₗ⁅ℂ⁆ q)
    [(coordinateRestrictedPair P φ).Presentation] [(coordinateRestrictedPair Q ψ).Presentation]
    (hi : e.symm.toLieHom.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion)
    (ha : (e.symm.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P φ).adjoint.coact.comp e.symm.toLinearMap)
    (hj : e.toLieHom.comp P.inclusion = (coordinateRestrictedPair Q ψ).inclusion)
    (hb : (e.toLinearMap.rTensor A).comp P.adjoint.coact =
      (coordinateRestrictedPair Q ψ).adjoint.coact.comp e.toLinearMap)
    (hψφ : ψ.comp φ = BialgHom.id ℂ A) (hφψ : φ.comp ψ = BialgHom.id ℂ B)
    (he : ∀ x : p, (e x).val = x.val)
    (hq : Function.Surjective N.parabolicData.compact.coordinate)
    (hc : φ.comp N.parabolicData.compact.coordinate = M.parabolicData.compact.coordinate)
    (Z : Representations.{0} L) :
    let T := Representations.restrictCompactFunctor (coordinatePairRestriction P φ) ⋙
      Representations.restrictLieFunctor e.symm.toLieHom hi ha
    let X := (D.inner.parameterFunctor D.zeroCharacter D.coarse_bracket).obj Z
    let Y := (D'.inner.parameterFunctor D'.zeroCharacter D'.coarse_bracket).obj Z
    ∃ a : T.obj X ≅ Y, ∀ z : X.V,
      D'.inner.parameterEvaluation D'.coarse_bracket D'.zeroCharacter Z
        (Representations.linearMap a.hom z) =
          D.inner.parameterEvaluation D.coarse_bracket D.zeroCharacter Z z := by
  have hc' : D'.inner.parabolicData.compact.coordinate.comp φ =
      D.inner.parabolicData.compact.coordinate := by
    ext z
    obtain ⟨x, rfl⟩ := hq z
    exact (congrArg D'.inner.parabolicData.compact.coordinate
      (DFunLike.congr_fun hc x)).trans ((D'.compact_square x).trans (D.compact_square x).symm)
  let S := D.inner.parabolicData.parabolic
  let S' := D'.inner.parabolicData.parabolic
  have hmem (x : p) : x ∈ S ↔ e x ∈ S' := by
    dsimp only [S, S']
    rw [D.inner_parabolic, D'.inner_parabolic]
    change x.val ∈ F.parabolicData.parabolic ↔ (e x).val ∈ F.parabolicData.parabolic
    rw [he]
  have hmap : S.map e.toLieHom = S' := by
    refine SetLike.ext fun w ↦ ?_
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hmem v).mp hv
    · intro hw
      exact ⟨e.symm w, (hmem _).mpr ((e.apply_symm_apply w).symm ▸ hw), e.apply_symm_apply w⟩
  let E := e.ofSubalgebras S S' hmap
  have hproj (v : S) : D.inner.parabolicData.projection v =
      D'.inner.parabolicData.projection (E v) := by
    apply Subtype.ext
    refine (D.inner_projection v).trans (Eq.trans ?_ (D'.inner_projection (E v)).symm)
    apply congrArg (fun z : F.parabolicData.parabolic ↦ (F.parabolicData.projection z).val)
    exact Subtype.ext (he v.val).symm
  let EK : D.inner.parabolicData.projection.toLinearMap.ker ≃ₗ[ℂ]
      D'.inner.parabolicData.projection.toLinearMap.ker :=
    { toFun := fun v ↦ ⟨E v.val, (hproj v.val).symm.trans v.property⟩
      invFun := fun v ↦ ⟨E.symm v.val, by
        change D.inner.parabolicData.projection (E.symm v.val) = 0
        rw [hproj, LieEquiv.apply_symm_apply]
        exact v.property⟩
      left_inv := fun v ↦ Subtype.ext (E.symm_apply_apply v.val)
      right_inv := fun v ↦ Subtype.ext (E.apply_symm_apply v.val)
      map_add' := fun _ _ ↦ Subtype.ext (E.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (E.map_smul _ _) }
  have hd (v : S) : D.inner.halfDensity.differential v =
      D'.inner.halfDensity.differential (E v) := by
    have htr := trace_eq_of_linearEquiv_intertwines EK (D.inner.kernelAdjoint v)
      (D'.inner.kernelAdjoint (E v)) (fun w ↦ Subtype.ext (E.map_lie v w.val))
    exact (D.inner.halfDensity_eq_kernelTrace v).trans
      ((congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) htr).trans
        (D'.inner.halfDensity_eq_kernelTrace (E v)).symm)
  exact normalizedCoordinateRestriction_iso P Q φ ψ e hi ha hj hb hψφ hφψ
    D.inner D'.inner D.coarse_bracket D'.coarse_bracket D.zeroCharacter D'.zeroCharacter Z
    E (fun _ ↦ rfl) hc' (by rw [D.zeroCharacter_value]; rfl)
    (by rw [D'.zeroCharacter_value]; rfl) hproj hd
    (fun v ↦ (D.zeroCharacter_differential v).trans (D'.zeroCharacter_differential (E v)).symm)

end ClassicalFPP.SectionFive
