import ClassicalFPP.LanglandsImageSigns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Representation Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V W J : Type*} [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup J] [Module ℂ J]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W} {η : Representation ℂ K J}

theorem intertwiningForm_group_invariant (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (A : ρ.IntertwiningMap σ)
    (hB : ∀ k x v, B (σ k x) (ρ k v) = B x v) (k : K) (v w : V) :
    intertwiningForm B A.toLinearMap (ρ k v) (ρ k w) =
      intertwiningForm B A.toLinearMap v w := by
  change B (A (ρ k v)) (ρ k w) = B (A v) w
  rw [A.isIntertwining ρ σ k v]
  exact hB k (A v) w

theorem selectedImageForm_group_invariant (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hB : B.SeparatingLeft) (A : ρ.IntertwiningMap σ)
    (hs : (intertwiningForm B A.toLinearMap).IsSymm)
    (e : A.range.toRepresentation.Equiv η)
    (hK : ∀ k v w, intertwiningForm B A.toLinearMap (ρ k v) (ρ k w) =
      intertwiningForm B A.toLinearMap v w) (k : K) (x y : J) :
    selectedImageForm B hB A.toLinearMap hs e.toLinearEquiv (η k x) (η k y) =
      selectedImageForm B hB A.toLinearMap hs e.toLinearEquiv x y := by
  obtain ⟨v, rfl⟩ := selectedImageProjection_surjective A e x
  obtain ⟨w, rfl⟩ := selectedImageProjection_surjective A e y
  rw [← (selectedImageProjection A e).isIntertwining ρ η k v,
    ← (selectedImageProjection A e).isIntertwining ρ η k w]
  simpa only [selectedImageProjection_form] using hK k v w

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [Module ℝ J] [IsScalarTower ℝ ℂ J]

theorem intertwiningForm_lie_invariant (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (A : V →ₗ[ℂ] W) (dV : L →ₗ⁅ℝ⁆ Module.End ℂ V) (dW : L →ₗ⁅ℝ⁆ Module.End ℂ W)
    (hA : ∀ X v, A (dV X v) = dW X (A v))
    (hB : ∀ X x v, B (dW X x) v + B x (dV X v) = 0) (X : L) (v w : V) :
    intertwiningForm B A (dV X v) w + intertwiningForm B A v (dV X w) = 0 := by
  change B (A (dV X v)) w + B (A v) (dV X w) = 0
  rw [hA]
  exact hB X (A v) w

theorem selectedImageForm_lie_invariant (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hB : B.SeparatingLeft) (A : ρ.IntertwiningMap σ)
    (hs : (intertwiningForm B A.toLinearMap).IsSymm)
    (e : A.range.toRepresentation.Equiv η)
    (dV : L →ₗ⁅ℝ⁆ Module.End ℂ V) (dJ : L →ₗ⁅ℝ⁆ Module.End ℂ J)
    (he : ∀ X v, selectedImageProjection A e (dV X v) = dJ X (selectedImageProjection A e v))
    (hL : ∀ X v w, intertwiningForm B A.toLinearMap (dV X v) w +
      intertwiningForm B A.toLinearMap v (dV X w) = 0) (X : L) (x y : J) :
    selectedImageForm B hB A.toLinearMap hs e.toLinearEquiv (dJ X x) y +
      selectedImageForm B hB A.toLinearMap hs e.toLinearEquiv x (dJ X y) = 0 := by
  obtain ⟨v, rfl⟩ := selectedImageProjection_surjective A e x
  obtain ⟨w, rfl⟩ := selectedImageProjection_surjective A e y
  rw [← he X v, ← he X w]
  simpa only [selectedImageProjection_form] using hL X v w

/-- The original invariant form descends with both actions through the supplied module image isomorphism. -/
theorem selectedImageForm_invariant (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hB : B.SeparatingLeft) (A : ρ.IntertwiningMap σ)
    (e : A.range.toRepresentation.Equiv η)
    (dV : L →ₗ⁅ℝ⁆ Module.End ℂ V) (dJ : L →ₗ⁅ℝ⁆ Module.End ℂ J)
    (he : ∀ X v, selectedImageProjection A e (dV X v) = dJ X (selectedImageProjection A e v))
    (h : IsInvariantHermitianForm ρ dV (intertwiningForm B A.toLinearMap)) :
    IsInvariantHermitianForm η dJ
      (selectedImageForm B hB A.toLinearMap h.1 e.toLinearEquiv) :=
  ⟨selectedImageForm_isSymm B hB A.toLinearMap h.1 e.toLinearEquiv,
    selectedImageForm_group_invariant B hB A h.1 e h.2.1,
    selectedImageForm_lie_invariant B hB A h.1 e dV dJ he h.2.2⟩

/-- The form from the normalized long operator descends along the specified
surjective quotient map when that map has the kernel of the long operator.
The equality of forms is evaluated on the original quotient map. -/
theorem prescribedQuotientForm_of_intertwiner
    (A : ρ.IntertwiningMap σ) (q : ρ.IntertwiningMap η) (hq : Function.Surjective q)
    (hker : A.toLinearMap.ker = q.toLinearMap.ker)
    (dV : L →ₗ⁅ℝ⁆ Module.End ℂ V) (dJ : L →ₗ⁅ℝ⁆ Module.End ℂ J)
    (hqLie : ∀ X v, q (dV X v) = dJ X (q v))
    (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (h : IsInvariantHermitianForm ρ dV (intertwiningForm B A.toLinearMap)) :
    ∃ H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ,
      IsInvariantHermitianForm η dJ H ∧ H.Nondegenerate ∧ ∀ v w, H (q v) (q w) = B (A v) w := by
  let e : A.toLinearMap.range ≃ₗ[ℂ] J := (A.toLinearMap.quotKerEquivRange.symm).trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (q.toLinearMap.quotKerEquivOfSurjective hq))
  have he (v : V) : e (A.toLinearMap.rangeRestrict v) = q v := by
    have hv : A.toLinearMap.quotKerEquivRange.symm (A.toLinearMap.rangeRestrict v) =
        A.toLinearMap.ker.mkQ v := A.toLinearMap.quotKerEquivRange_symm_apply_image v _
    simp only [e, LinearEquiv.trans_apply, hv, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk, Submodule.mkQ_apply]
    rfl
  let E : A.range.toRepresentation.Equiv η := Representation.Equiv.mk e (fun k ↦ by
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := A.toLinearMap.surjective_rangeRestrict y
    change e (A.range.toRepresentation k (A.toLinearMap.rangeRestrict v)) =
      η k (e (A.toLinearMap.rangeRestrict v))
    have hk : A.range.toRepresentation k (A.toLinearMap.rangeRestrict v) =
        A.toLinearMap.rangeRestrict (ρ k v) := by
      apply Subtype.ext
      exact (A.isIntertwining ρ σ k v).symm
    rw [hk, he, he, q.isIntertwining ρ η k v])
  have hqE (v : V) : selectedImageProjection A E v = q v := he v
  refine ⟨selectedImageForm B hB A.toLinearMap h.1 E.toLinearEquiv, ?_,
    selectedImageForm_nondegenerate B hB A.toLinearMap h.1 E.toLinearEquiv, ?_⟩
  · apply selectedImageForm_invariant B hB A E dV dJ _ h
    intro X v
    simpa only [hqE] using hqLie X v
  · intro v w
    rw [← hqE v, ← hqE w, selectedImageProjection_form]
    rfl

end ClassicalFPP
