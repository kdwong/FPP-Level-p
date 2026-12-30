import ClassicalFPP.SectionFourTrivialAllPointMorphisms
import ClassicalFPP.SectionFourTrivialEndCartanConjugation
import ClassicalFPP.SectionFourTrivialEndTensorTransition
import ClassicalFPP.PairTensor

noncomputable section

set_option quotPrecheck false

open CategoryTheory Matrix Representation WithConv LieAlgebra
open ClassicalFPP.RationalComodule ClassicalFPP.SplitSymplecticEnd
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem restrictedPointIntertwines
    {D E U W : Type} [CommRing D] [CommRing E] [HopfAlgebra ℂ D] [HopfAlgebra ℂ E]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (res : D →ₐc[ℂ] E) (σ : TauCeti.Comodule ℂ D U) (τ : TauCeti.Comodule ℂ E W)
    (f : U →ₗ[ℂ] W)
    (h : ∀ (p : E →ₐ[ℂ] ℂ) (u : U),
      f (atPoint (p.comp res.toAlgHom) σ u) = atPoint p τ (f u)) :
    ∀ p, f.comp (((pointRepresentation σ).comp (BialgHom.mapDomain res)) p) =
      ((pointRepresentation τ) p).comp f :=
  fun p ↦ LinearMap.ext fun u ↦ h p.ofConv u

section EndEvaluations

variable {D E g l : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates D g} [P.Presentation] {Q : GKCoordinates E l} [Q.Presentation]

local notation "K" => WithConv (D →ₐ[ℂ] ℂ)
local notation "C" => WithConv (E →ₐ[ℂ] ℂ)

/-- The compact reflection determines the axis on both multiplicity spaces.
On the source side compact reciprocity also gives a lift with that axis. -/
theorem endTensorEvaluations
    {I W : Type} [Fintype I] [LinearOrder I] [AddCommGroup W] [Module ℂ W]
    (i : I) (Z : Representations.{0} Q) (V : Bool → Representations.{0} P)
    (res : D →ₐc[ℂ] E) (ev : ∀ d : Bool, (V d).V →ₗ[ℂ] Z.V)
    (τ₀ τ₁ : Representation ℂ K (I → ℂ)) (ω : Representation ℂ K W)
    (hε : ∀ (d : Bool) (p : E →ₐ[ℂ] ℂ) (u : (V d).V),
      ev d (atPoint (p.comp res.toAlgHom) (V d).coaction u) = atPoint p Z.coaction (ev d u))
    (hFrob : ∀ ψ : (I → ℂ) ⊗[ℂ] W →ₗ[ℂ] Z.V,
      (∀ (p : E →ₐ[ℂ] ℂ) u, ψ ((τ₀.tprod ω) (toConv (p.comp res.toAlgHom)) u) =
        atPoint p Z.coaction (ψ u)) →
      ∃ L : (τ₀.tprod ω).IntertwiningMap (pointRepresentation (V false).coaction),
        (ev false).comp L.toLinearMap = ψ)
    (s : C) (a b : ℂ) (hab : a ≠ b)
    (hs₀ : ∀ v, v i = 0 → τ₀ (BialgHom.mapDomain res s) v = a • v)
    (hs₁ : ∀ v, v i = 0 → τ₁ (BialgHom.mapDomain res s) v = a • v)
    (hω : ∀ w, ω (BialgHom.mapDomain res s) w = w)
    (hρ : ∀ z : Z.V, pointRepresentation Z.coaction s z = b • z)
    (haxis : ∀ k v, (τ₀ (BialgHom.mapDomain res k) v) i = (τ₁ (BialgHom.mapDomain res k) v) i) :
    (∀ F : (τ₁.tprod ω).IntertwiningMap (pointRepresentation (V false).coaction),
      ∃ (L : (τ₀.tprod ω).IntertwiningMap (pointRepresentation (V false).coaction)) (g : W →ₗ[ℂ] Z.V),
        (∀ u w, ev false (L (u ⊗ₜ[ℂ] w)) = u i • g w) ∧ ∀ u w, ev false (F (u ⊗ₜ[ℂ] w)) = u i • g w) ∧
    (∀ L : (τ₀.tprod ω).IntertwiningMap (pointRepresentation (V true).coaction),
      ∃ g : W →ₗ[ℂ] Z.V, ∀ u w, ev true (L (u ⊗ₜ[ℂ] w)) = u i • g w) := by
  let ι (d : Bool) := restrictedPointIntertwines res (V d).coaction Z.coaction (ev d) (hε d)
  constructor
  · exact endSourceTensorLift_of_compactReciprocity i (BialgHom.mapDomain res)
      (pointRepresentation Z.coaction) (pointRepresentation (V false).coaction) τ₀ τ₁ ω
      ⟨ev false, ι false⟩ (fun ψ ↦ hFrob ψ.toLinearMap
        (fun p u ↦ ψ.isIntertwining _ _ (toConv p) u)) s a b hab hs₁ hω hρ haxis
  · exact endTensor_evaluation_axis i (BialgHom.mapDomain res) (pointRepresentation Z.coaction)
      (pointRepresentation (V true).coaction) τ₀ ω ⟨ev true, ι true⟩ s a b hab hs₀ hω hρ

set_option maxHeartbeats 1400000 in
/-- After the residual turn the evaluated end comparison has the same
normalization and the required sign on the upper symmetric operators. -/
theorem endTensorRaisedAfterTurn
    {W : Type} [AddCommGroup W] [Module ℂ W] {m : ℕ} (i₀ : Fin (m + 1))
    (Z : Representations.{0} Q) (V : Bool → Representations.{0} P) (T : V false ⟶ V true)
    (ev : ∀ d : Bool, (V d).V →ₗ[ℂ] Z.V)
    (θ₀ θ₁ : Representation ℂ K (Fin (m + 1) → ℂ)) (η : Representation ℂ K W)
    (coeff : LieAlgebra.Symplectic.sp {j : Fin (m + 1) // j ≠ i₀} ℂ →ₗ⁅ℂ⁆ Module.End ℂ Z.V)
    (j₀ j₁ : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ g) (z₀ : ℂ)
    (G G' : K → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hInverse : ∀ p : K, G p * G' p = 1)
    (hSource : ∀ p u, θ₀ p u = (G p).det ^ (m + 1) • ((G' p).transpose *ᵥ u))
    (hTarget : ∀ p u, θ₁ p u = (G p).det ^ (m + 1) • (G p *ᵥ u))
    (hΓ : ∀ (p : K) (B₀ : symmetricMatrices (Fin (m + 1))) (z : (V false).V),
      pointRepresentation (V false).coaction p ((V false).action (j₀ (upperRightSymmetricLieMap B₀)) z) =
        (V false).action (j₀ (upperRightSymmetricLieMap (symmetricCongruence (G p) B₀)))
          (pointRepresentation (V false).coaction p z))
    (hsep : ∀ z, (∀ p : K, ev false (atPoint p.ofConv (V false).coaction z) = 0) → z = 0)
    (hP₀ : ∀ (Y : endLineStabilizer i₀) z,
      ev false ((V false).action (j₀ ⟨Y.val,Y.property.1⟩) z) = endNormalizedInducingAction i₀ coeff z₀ Y (ev false z))
    (hP₁ : ∀ (Y : endLineStabilizer i₀) z,
      ev true ((V true).action (j₁ ⟨Y.val,Y.property.1⟩) z) = endNormalizedInducingAction i₀ coeff (-z₀) Y (ev true z))
    (hK : ∀ (d : Bool) (L : (θ₀.tprod η).IntertwiningMap (pointRepresentation (V d).coaction))
      (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (u : Fin (m + 1) → ℂ) (w : W),
      (V d).action (j₀ ⟨compactBlock M,compactBlock_mem_symplectic M⟩)
        (L (u ⊗ₜ[ℂ] w)) = L (determinantDualAction ((m + 1 : ℕ) : ℂ) M u ⊗ₜ[ℂ] w))
    (hN : ∀ L : (θ₀.tprod η).IntertwiningMap (pointRepresentation (V false).coaction),
      (ev true).comp ((restrictMorphismToAllPoints T).comp L).toLinearMap = (ev false).comp L.toLinearMap)
    (hLift : ∀ F : (θ₁.tprod η).IntertwiningMap (pointRepresentation (V false).coaction),
      ∃ (L : (θ₀.tprod η).IntertwiningMap (pointRepresentation (V false).coaction)) (g : W →ₗ[ℂ] Z.V),
        (∀ u w, ev false (L (u ⊗ₜ[ℂ] w)) = u i₀ • g w) ∧ ∀ u w, ev false (F (u ⊗ₜ[ℂ] w)) = u i₀ • g w)
    (hAxis : ∀ L : (θ₀.tprod η).IntertwiningMap (pointRepresentation (V true).coaction),
      ∃ g : W →ₗ[ℂ] Z.V, ∀ u w, ev true (L (u ⊗ₜ[ℂ] w)) = u i₀ • g w)
    (pᵣ : K) (cᵣ : ℂ) (hcᵣ : cᵣ ≠ 0) (hωᵣ : η pᵣ = 1)
    (hScale : ∀ u, (θ₀ pᵣ u) i₀ = cᵣ * u i₀)
    (hAdjoint : ∀ Y, atPoint pᵣ.ofConv P.adjoint (j₀ (endCompactQuarterTurnLieEquiv (Fin (m + 1)) Y)) = j₁ Y)
    (hx : (m : ℝ) + 1 < z₀.re) :
    Function.Injective (IntertwiningMap.llcomp (θ₁.tprod η)
      (pointRepresentation (V false).coaction) (pointRepresentation (V true).coaction)
      (restrictMorphismToAllPoints T)) := by
  let π₀ := pointRepresentation (V false).coaction
  let π₁ := pointRepresentation (V true).coaction
  let iKS := restrictMorphismToAllPoints T
  let j' := j₀.comp (endCompactQuarterTurnLieEquiv (Fin (m + 1))).toLieHom
  have hNormᵣ (L₀ : (θ₀.tprod η).IntertwiningMap π₁) (z) :
      ev true (L₀ ((θ₀.tprod η) pᵣ z)) = cᵣ • ev true (L₀ z) := by
    let g := Classical.choose (hAxis L₀)
    have hg := Classical.choose_spec (hAxis L₀)
    have he : (ev true).comp (L₀.toLinearMap.comp ((θ₀.tprod η) pᵣ)) =
        cᵣ • ((ev true).comp L₀.toLinearMap) := by
      apply TensorProduct.ext'
      intro u w
      change ev true (L₀ (θ₀ pᵣ u ⊗ₜ[ℂ] η pᵣ w)) = cᵣ • ev true (L₀ (u ⊗ₜ[ℂ] w))
      rw [hωᵣ,Module.End.one_apply,hg,hg,smul_smul]
      exact congrArg (fun s₀ : ℂ ↦ s₀ • g w)
        (hScale u)
    exact DFunLike.congr_fun he z
  have hTurn (Y : endLineStabilizer i₀) (u : (V true).V) :
      π₁ pᵣ (((V true).action.comp j') ⟨Y.val, Y.property.1⟩ u) =
        ((V true).action.comp j₁) ⟨Y.val, Y.property.1⟩ (π₁ pᵣ u) := by
    let Y₁ : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ := ⟨Y.val, Y.property.1⟩
    have hAdj := hAdjoint Y₁
    exact ((V true).atPoint_action pᵣ.ofConv (j' Y₁) u).trans
      (congrArg (fun D ↦ (V true).action D (π₁ pᵣ u)) hAdj)
  obtain ⟨hEval',hNorm'⟩ := endWall_correctedTargetEvaluation (i := i₀) π₁ (θ₀.tprod η) pᵣ
    ((V true).action.comp j') ((V true).action.comp j₁) (ev true) coeff (-z₀) cᵣ hcᵣ
    hTurn hP₁ hNormᵣ
  have hInt (B₀ : symmetricMatrices (Fin (m + 1))) (u : (V false).V) :
      iKS (((V false).action.comp j₀) (upperRightSymmetricLieMap B₀) u) =
        (-1 : ℂ) • (((V true).action.comp j') (upperRightSymmetricLieMap B₀) (iKS u)) := by
    refine ((Representations.morphism_intertwines T).1 (j₀ (upperRightSymmetricLieMap B₀)) u).trans ?_
    change (V true).action (j₀ (upperRightSymmetricLieMap B₀)) (iKS u) =
      (-1 : ℂ) • (V true).action
        (j₀ (endCompactQuarterTurnLieEquiv (Fin (m + 1)) (upperRightSymmetricLieMap B₀))) (iKS u)
    rw [endCompactQuarterTurnLieEquiv_upperRight,map_neg,map_neg,LinearMap.neg_apply,neg_one_smul,neg_neg]
  have hnum : -z₀ + (Fintype.card (Fin (m + 1)) : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.neg_re,Fintype.card_fin,Complex.natCast_re,Complex.zero_re] at hh
    push_cast at hh
    linarith only [hx, hh]
  let ev₁ := cᵣ⁻¹ • (ev true).comp (π₁ pᵣ)
  have hSepPoint (u z : (V false).V)
      (h : ∀ p : K, ev false (π₀ p u) = ev false (π₀ p z)) : u = z := by
    apply sub_eq_zero.mp
    apply hsep
    intro p
    change ev false (π₀ p (u - z)) = 0
    rw [map_sub, map_sub, h p, sub_self]
  have hCompactTurn (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
      j' ⟨compactBlock M,compactBlock_mem_symplectic M⟩ =
        j₀ ⟨compactBlock M,compactBlock_mem_symplectic M⟩ :=
    congrArg j₀ (endCompactQuarterTurnLieEquiv_compactBlock (Fin (m + 1)) M)
  have hTransition := endWall_raised_tensor_multiplicity_injective (I := Fin (m + 1)) («K» := K) (W := W)
    (S := (V false).V) (T := (V true).V) (H := Z.V) i₀ π₀ π₁ θ₀ θ₁ η coeff
    ((V false).action.comp j₀) ((V true).action.comp j') (ev false) ev₁ iKS
  exact hTransition G G' hInverse
    (by simpa only [Fintype.card_fin] using hSource)
    (by simpa only [Fintype.card_fin] using hTarget)
    hΓ hSepPoint z₀ hP₀ hEval'
    (fun map M u w ↦ by
      change (V false).action (j₀ ⟨compactBlock M,compactBlock_mem_symplectic M⟩)
        (map (u ⊗ₜ[ℂ] w)) = _
      rw [Fintype.card_fin]
      exact hK false map M u w)
    (fun map M u w ↦ by
      change (V true).action (j' ⟨compactBlock M,compactBlock_mem_symplectic M⟩)
        (map (u ⊗ₜ[ℂ] w)) = _
      rw [hCompactTurn M]
      rw [Fintype.card_fin]
      exact hK true map M u w)
    (fun map ↦ (hNorm' (iKS.comp map)).trans (hN map)) (-1) (by norm_num) hInt hLift hnum

end EndEvaluations

end ClassicalFPP.SectionFour
