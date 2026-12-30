import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.Scalar
import AlgebraicFPP.CompactRealization

/-! Invariance of the form under a reflection in the real general
linear group, up to a sign. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 320000

namespace ClassicalFPP.SectionNine
open ABPTV

private theorem involution_scalar_sign {V : Type} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (e : V ≃ₗ[ℂ] V) (he : Function.Involutive e)
    {r : ℂ} (hs : ∀ v w, H (e v) (e w) = r * H v w) :
    (∀ v w, H (e v) (e w) = H v w) ∨ (∀ v w, H (e v) (e w) = -H v w) := by
  by_cases hz : ∀ v w, H v w = 0
  · exact Or.inl fun v w ↦ (hz _ _).trans (hz v w).symm
  push Not at hz
  obtain ⟨v,w,h⟩ := hz
  have hsq : r * r = 1 := by
    apply mul_right_cancel₀ h
    rw [mul_assoc, ← hs v w, ← hs (e v) (e w), he v, he w, one_mul]
  have hf : (r - 1) * (r + 1) = 0 := by
    rw [sub_mul, one_mul, mul_add, hsq, mul_one, add_comm 1, sub_self]
  rcases mul_eq_zero.mp hf with h₁|h₁
  · left
    simpa only [sub_eq_zero.mp h₁, one_mul] using hs
  · right
    simpa only [eq_neg_of_add_eq_zero_left h₁, neg_one_mul] using hs

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {R : P.pairCoordinates.Presentation} {X : HC.{0} R.pair}

/-- On a simple Harish–Chandra module an involution normalizing
the real compact and Lie actions preserves or negates the form. -/
theorem reflection_form_sign (K : CompactRealization A₀) (hX : Simple X)
    (H : InvariantHermitianForm (P := P) R X) (hH : H.Nondegenerate)
    (e : X.obj.V ≃ₗ[ℂ] X.obj.V) (he : Function.Involutive e)
    (hk : ∀ k, ∃ k', ∀ v, e (actAtRealPoint R X k v) = actAtRealPoint R X k' (e v))
    (hl : ∀ Y : g₀, ∃ Y' : g₀, ∀ v, e (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) =
      X.obj.lieAction (1 ⊗ₜ[ℝ] Y') (e v)) :
    (∀ v w, H.toForm (e v) (e w) = H.toForm v w) ∨
      (∀ v w, H.toForm (e v) (e w) = -H.toForm v w) := by
  let G : InvariantHermitianForm (P := P) R X := by
    refine ⟨(H.toForm.comp e.toLinearMap).compl₂ e.toLinearMap, ⟨fun v w ↦ ?_⟩, ?_, ?_⟩
    · exact H.property.1.eq (e v) (e w)
    · intro k v w
      obtain ⟨k',hk'⟩ := hk k
      change H.toForm (e (actAtRealPoint R X k v)) (e (actAtRealPoint R X k w)) =
        H.toForm (e v) (e w)
      rw [hk',hk']
      exact H.property.2.1 k' (e v) (e w)
    · intro Y v w
      obtain ⟨Y',hY⟩ := hl Y
      change H.toForm (e (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v)) (e w) +
        H.toForm (e v) (e (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) w)) = 0
      rw [hY,hY]
      exact H.property.2.2 Y' (e v) (e w)
  have hG : G.Nondegenerate := by
    constructor
    · intro v hv
      apply e.injective
      rw [map_zero]
      apply hH.1
      intro w
      obtain ⟨u,rfl⟩ := e.surjective w
      exact hv u
    · intro v hv
      apply e.injective
      rw [map_zero]
      apply hH.2
      intro w
      obtain ⟨u,rfl⟩ := e.surjective w
      exact hv u
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  obtain ⟨r,_,hr⟩ := H.scalar_of_simple K.complexPoints K.separating
    (fun k ↦ (K.point k).ofConv) (fun _ ↦ rfl) G K.regular hX hH hG
  apply involution_scalar_sign H.toForm e he (r := (r : ℂ))
  intro v w
  exact LinearMap.congr_fun (LinearMap.congr_fun hr v) w

end ClassicalFPP.SectionNine
