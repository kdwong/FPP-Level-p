import ClassicalFPP.SectionSixSpinDescent
import ClassicalFPP.RealInflation
import ClassicalFPP.WeaklyGoodRealization
import ClassicalFPP.FirstLevel

/-! The last reduction of Section 6, from nongenuine spin modules to orthogonal modules. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A
local notation "C₁" => ℂ ⊗[ℝ] B

variable (ψ : A →ₐc[ℝ] B) (hψ : Function.Injective ψ)
  (e : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (he : ∀ T, (tangentFunctional (ℂ ⊗[ℝ] B) T).comp
    (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) ψ).toCoalgHom.toLinearMap =
    tangentFunctional (ℂ ⊗[ℝ] A) (e T))

local notation "φ" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) ψ
local notation "inj" => complexifiedCoordinate_injective ψ hψ
local notation "π" => inflatedCartanPair P (φ) e he

/-- The invariant Hermitian form descends without any choice of
normalization. -/
theorem form_down (hsurj : ∀ k : A →ₐ[ℝ] ℝ, ∃ q : B →ₐ[ℝ] ℝ, q.comp ψ.toAlgHom = k)
    (Y : HarishChandraAction P V) (H : (inflatedHarishChandraAction (φ) (inj) e he Y).InvariantHermitianForm) :
    ∃ F : Y.InvariantHermitianForm, F.toForm = H.toForm := by
  refine ⟨⟨H.toForm, H.property.1, ?_, H.property.2.2⟩, rfl⟩
  intro k v w
  obtain ⟨q, rfl⟩ := hsurj k
  rw [← inflatedHarishChandraAction_actAtRealPoint ψ hψ e he Y q,
    ← inflatedHarishChandraAction_actAtRealPoint ψ hψ e he Y q]
  exact H.property.2.1 q v w

/-- For a nongenuine spin module Theorem 1.1 reduces to its statement
for the descended orthogonal module. From the central covering lemma
only inflation of a proper weakly good realization is used. -/
theorem nongenuine_spin_conclusion [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g)]
    (hq : QuotientCoordinates (φ))
    (hsurj : ∀ k : A →ₐ[ℝ] ℝ, ∃ q : B →ₐ[ℝ] ℝ, q.comp ψ.toAlgHom = k)
    (hlift : ∀ Y : HarishChandraAction P V, Y.HasProperWeaklyGoodRangeRealization →
      (inflatedHarishChandraAction (φ) (inj) e he Y).HasProperWeaklyGoodRangeRealization)
    (D : CompactWeightData P) (X : HarishChandraAction (π) V)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      WithConv.toConv (k.ofConv.comp (φ).toAlgHom) = 1 →
      ∀ v, atPoint k.ofConv X.compactAction v = v)
    (hi : X.IsIrreducible) (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (hno : ¬ X.HasProperWeaklyGoodRangeRealization)
    (horth : ∀ Y : HarishChandraAction P V, inflatedHarishChandraAction (φ) (inj) e he Y = X →
      Y.IsIrreducible → (¬ Y.HasProperWeaklyGoodRangeRealization) →
      ∀ F : Y.InvariantHermitianForm, F.Nondegenerate →
        IndefiniteOn F.toForm (Y.firstNoncompactLevel D)) :
    IndefiniteOn H.toForm
      (X.firstNoncompactLevel (inflatedCompactWeightData (φ) (inj) e he D)) := by
  obtain ⟨Y, rfl⟩ := nongenuine_descends (φ) (inj) e he hq X hk
  obtain ⟨F, hf⟩ := form_down ψ hψ e he hsurj Y H
  have hF : F.Nondegenerate := by
    change F.toForm.Nondegenerate
    rw [hf]
    exact hH
  rw [← hf, firstNoncompactLevel_inflatedHarishChandraAction]
  exact horth Y rfl ((inflatedHarishChandraAction_irreducible_iff (φ) (inj) e he Y).mp hi)
    (fun h ↦ hno (hlift Y h)) F hF

end ClassicalFPP.SectionSix
