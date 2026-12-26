import ClassicalFPP.InflatedHarishChandra
import ClassicalFPP.ComplexPointFamily

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

variable {A B : Type*} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]

/-- An injective real coordinate map remains injective after complexification. -/
theorem complexifiedCoordinate_injective (ψ : A →ₐc[ℝ] B) (hψ : Function.Injective ψ) :
    Function.Injective (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) ψ) :=
  TensorProduct.map_injective_of_flat_flat (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ψ.toLinearMap
    Function.injective_id hψ

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} (ψ : A →ₐc[ℝ] B) (hψ : Function.Injective ψ)

local notation "φ" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) ψ
local notation "hφ" => complexifiedCoordinate_injective ψ hψ

variable (e : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (he : ∀ T, (tangentFunctional (ℂ ⊗[ℝ] B) T).comp (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) ψ).toCoalgHom.toLinearMap =
    tangentFunctional (ℂ ⊗[ℝ] A) (e T))
  {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- The inflated compact action at a real point is the original action
at its image under the covering. -/
theorem inflatedHarishChandraAction_actAtRealPoint (X : HarishChandraAction P U) (k : B →ₐ[ℝ] ℝ) (v : U) :
    (inflatedHarishChandraAction φ hφ e he X).actAtRealPoint k v =
      X.actAtRealPoint (k.comp ψ.toAlgHom) v := by
  have hp : (complexPoint B k).comp (φ).toAlgHom = complexPoint A (k.comp ψ.toAlgHom) := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    rfl
  have hl : (complexPoint B k).toLinearMap.comp (φ).toCoalgHom.toLinearMap =
      (complexPoint A (k.comp ψ.toAlgHom)).toLinearMap := congrArg AlgHom.toLinearMap hp
  let _ := X.compactAction
  let _ := corestrictRationalComodule (φ).toCoalgHom X.compactAction
  have h := corestrict_coactComponent (φ).toCoalgHom X.compactAction (complexPoint B k).toLinearMap v
  rw [hl] at h
  exact h

/-- The same Hermitian form remains invariant after real inflation. -/
def inflatedInvariantHermitianForm (X : HarishChandraAction P U) (H : X.InvariantHermitianForm) :
    (inflatedHarishChandraAction φ hφ e he X).InvariantHermitianForm := by
  refine ⟨H.toForm, H.property.1, ?_, H.property.2.2⟩
  intro k v w
  rw [inflatedHarishChandraAction_actAtRealPoint ψ hψ e he X k v,
    inflatedHarishChandraAction_actAtRealPoint ψ hψ e he X k w]
  exact H.property.2.1 (k.comp ψ.toAlgHom) v w

/-- Positivity on the full first noncompact level is preserved and reflected. -/
theorem positiveOnFirstNoncompactLevel_inflated_iff
    (X : HarishChandraAction P U) (H : X.InvariantHermitianForm) (D : CompactWeightData P) :
    (inflatedInvariantHermitianForm ψ hψ e he X H).PositiveOnFirstNoncompactLevel
      (inflatedCompactWeightData φ hφ e he D) ↔ H.PositiveOnFirstNoncompactLevel D := by
  change (∀ v ∈ (inflatedHarishChandraAction φ hφ e he X).firstNoncompactLevel
    (inflatedCompactWeightData φ hφ e he D), v ≠ 0 → 0 < (H.toForm v v).re) ↔ _
  rw [firstNoncompactLevel_inflatedHarishChandraAction φ hφ e he X D]
  rfl

end ClassicalFPP
