import AlgebraicFPP.RealReflectionForm
import AlgebraicFPP.JointNormalization
import AlgebraicFPP.HCFirstLevel

/-! The sign of an extension across a compact reflection. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000

namespace ClassicalFPP.SectionNine
open ABPTV

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  (R : P.pairCoordinates.Presentation) (D : CompactWeightData P) (X : HC.{0} R.pair)

/-- If a compact reflection carries a lowest isotypic component into
the first level, either the form extends invariantly or both signs occur
on the first level. The form need not be positive on the lowest type. -/
theorem reflection_invariant_or_indefinite (K : CompactRealization A₀) (hX : Simple X)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H)
    (e : X.obj.V ≃ₗ[ℂ] X.obj.V) (he : Function.Involutive e)
    (hk : ∀ k, ∃ k', ∀ v, e (actAtRealPoint R X k v) = actAtRealPoint R X k' (e v))
    (hl : ∀ Y : g₀, ∃ Y' : g₀, ∀ v, e (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) =
      X.obj.lieAction (1 ⊗ₜ[ℝ] Y') (e v))
    (δ : CompactType A₀) (hδ : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ)
    (hs : ∀ v ∈ δ.isotypic (inCoordinates (P := P.pairCoordinates) R X).coaction,
      e v ∈ ABPTV.firstLevel R D X) :
    (∀ v w, H (e v) (e w) = H v w) ∨ IndefiniteOn H (ABPTV.firstLevel R D X) := by
  let b := coordinateForm R X H hH
  rcases reflection_form_sign K hX b hH.2.2 e he hk hl with hp | hn
  · exact Or.inl hp
  right
  change ∀ v w, H (e v) (e w) = -H v w at hn
  obtain ⟨G,_,hG,v,hv,hp⟩ := joint_normalization R X H K hH δ hδ.1
  apply indefinite_of_normalized hG
  refine ⟨v,ABPTV.isotypic_le_firstLevel R X D hδ (Or.inl rfl) hv,e v,hs v hv,hp,?_⟩
  have hneg : (G (e v) (e v)).re = -(G v v).re := by
    rcases hG with h|h <;> simp only [h, LinearMap.neg_apply, hn, Complex.neg_re]
  exact hneg.trans_lt (neg_lt_zero.mpr hp)

end ClassicalFPP.SectionNine
