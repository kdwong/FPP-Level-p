import AlgebraicFPP.RealReflectedCost
import AlgebraicFPP.RealOrthogonalRestriction
import AlgebraicFPP.RealReflectionSigns

/-! The reflected lowest compact type and the invariant form. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 380000

namespace ClassicalFPP.SectionNine.TypeBD.Matrices
open ABPTV Rows TypeC

variable {A₀ g₀ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
    {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
    {m : ℕ} (M : Matrices D (m+1) false) (C : BottomLayerCartan D Q)
    (R : P.pairCoordinates.Presentation) (X : HC.{0} R.pair)

include C in
/-- The reflection need not preserve the orientation of the lowest
compact type. Its image still belongs to the lowest part of the first level. -/
theorem reflection_on_lowest (hD : D.HasKillingNorm) (hm : 2 ≤ m+1)
    {μ : Fin (m+1) → ℕ} {δ σ : CompactType A₀}
    (hδ : D.IsHighestWeight δ (weight M.q (row μ)))
    (hl : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ)
    (hs : M.Constituent μ σ)
    (α : R.K → R.K) (e : X.obj.V →ₗ[ℂ] X.obj.V)
    (t : (Fin σ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ))
    (he : ∀ k v, e (X.obj.compactAction (α k) v) = X.obj.compactAction k (e v))
    (ht : ∀ k w, t (R.action σ.action k w) = R.action δ.action (α k) (t w)) :
    ∀ v ∈ δ.isotypic (inCoordinates (P := P.pairCoordinates) R X).coaction,
      e v ∈ ABPTV.firstLevel R D X := by
  intro v hv
  let c := (inCoordinates (P := P.pairCoordinates) R X).coaction
  have hle : σ.isotypic c ≤ ABPTV.firstLevel R D X := by
    by_cases ho : σ.Occurs c
    · exact ABPTV.isotypic_le_firstLevel R X D (M.constituent_lowest C hD hm hδ hl hs ho) (Or.inl rfl)
    rw [σ.isotypic_eq_bot_of_absent c ho]
    exact bot_le
  apply hle
  dsimp only [c]
  rw [← inCoordinates_isotypic (S := P.pairCoordinates) R X σ]
  rw [← inCoordinates_isotypic (S := P.pairCoordinates) R X δ] at hv
  exact conjugate_isotypic (R.action δ.action) (R.action σ.action) X.obj.compactAction α e t he ht v hv

include C in
/-- The extension across the other component either preserves the given
Hermitian form or supplies witnesses of both signs at the first level. -/
theorem reflection_alternative (hD : D.HasKillingNorm) (hm : 2 ≤ m+1)
    (K : CompactRealization A₀) (hX : Simple X)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H)
    {μ : Fin (m+1) → ℕ} {δ σ : CompactType A₀}
    (hδ : D.IsHighestWeight δ (weight M.q (row μ)))
    (hl : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ)
    (hs : M.Constituent μ σ)
    (α : R.K → R.K) (e : X.obj.V ≃ₗ[ℂ] X.obj.V)
    (t : (Fin σ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ))
    (he : ∀ k v, e (X.obj.compactAction (α k) v) = X.obj.compactAction k (e v))
    (ht : ∀ k w, t (R.action σ.action k w) = R.action δ.action (α k) (t w))
    (h₂ : Function.Involutive e)
    (hk : ∀ k, ∃ k', ∀ v, e (actAtRealPoint R X k v) = actAtRealPoint R X k' (e v))
    (hg : ∀ Y : g₀, ∃ Y' : g₀, ∀ v, e (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) =
      X.obj.lieAction (1 ⊗ₜ[ℝ] Y') (e v)) :
    (∀ v w, H (e v) (e w) = H v w) ∨ IndefiniteOn H (ABPTV.firstLevel R D X) :=
  reflection_invariant_or_indefinite R D X K hX H hH e h₂ hk hg δ hl
    (M.reflection_on_lowest C R X hD hm hδ hl hs α e.toLinearMap t he ht)

end ClassicalFPP.SectionNine.TypeBD.Matrices
