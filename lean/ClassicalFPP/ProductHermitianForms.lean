import ClassicalFPP.TensorHermitianFactorization
import ClassicalFPP.HarishChandraForms

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.HarishChandraAction

variable {A B g h V W K : Type*} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {P : CartanPair A g} {Q : CartanPair B h} (X : HarishChandraAction P V) (Y : HarishChandraAction Q W)
  (ε : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k => (ε k).ofConv)
  (κ : K → A →ₐ[ℝ] ℝ) (hκ : ∀ k, (ε k).ofConv = complexPoint A (κ k))
  (hc : ∀ a : ℂ ⊗[ℝ] A, Continuous fun k => (ε k).ofConv a)

include ε hε κ hκ hc in
/-- The invariant Hermitian form on an external tensor product factors once the
first Harish–Chandra factor is irreducible. This is the form comparison in Corollary 10.2. -/
theorem factor_invariantHermitianForm (hX : X.IsIrreducible)
    (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ) (hb : b.IsSymm) (hne : b ≠ 0)
    (hK₁ : ∀ k v v' w w',
      b (X.actAtRealPoint k v ⊗ₜ[ℂ] w) (X.actAtRealPoint k v' ⊗ₜ[ℂ] w') =
        b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w'))
    (hL₁ : ∀ (z : g) v v' w w',
      b (X.lieAction (1 ⊗ₜ[ℝ] z) v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') +
        b (v ⊗ₜ[ℂ] w) (X.lieAction (1 ⊗ₜ[ℝ] z) v' ⊗ₜ[ℂ] w') = 0)
    (hK₂ : ∀ k v v' w w',
      b (v ⊗ₜ[ℂ] Y.actAtRealPoint k w) (v' ⊗ₜ[ℂ] Y.actAtRealPoint k w') =
        b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w'))
    (hL₂ : ∀ (z : h) v v' w w',
      b (v ⊗ₜ[ℂ] Y.lieAction (1 ⊗ₜ[ℝ] z) w) (v' ⊗ₜ[ℂ] w') +
        b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] Y.lieAction (1 ⊗ₜ[ℝ] z) w') = 0) :
    ∃ (H : X.InvariantHermitianForm) (G : Y.InvariantHermitianForm),
      H.toForm ≠ 0 ∧ G.toForm ≠ 0 ∧
      ∀ v v' w w', b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') = H.toForm v v' * G.toForm w w' := by
  obtain ⟨v₀, w₀, hd⟩ := exists_pureTensor_diagonal_ne_zero b hne
  let H (w : W) : X.InvariantHermitianForm :=
    ⟨leftTensorForm b w, leftTensorForm_symm b hb w,
      fun k v v' => hK₁ k v v' w w, fun z v v' => hL₁ z v v' w w⟩
  have hH : (H w₀).toForm ≠ 0 := by
    intro hz
    exact hd (congrArg (fun f : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ => f v₀ v₀) hz)
  have hprop (w : W) : ∃ c : ℂ, leftTensorForm b w = c • (H w₀).toForm := by
    by_cases hz : (H w).toForm = 0
    · exact ⟨0, by change (H w).toForm = _; rw [hz, zero_smul]⟩
    · obtain ⟨r, _, hr⟩ := InvariantHermitianForm.exists_nonzero_real_scalar
        (H w₀) ε hε κ hκ (H w) hc hX hH hz
      exact ⟨(r : ℂ), hr⟩
  let d := b (v₀ ⊗ₜ[ℂ] w₀) (v₀ ⊗ₜ[ℂ] w₀)
  have hds : (starRingEnd ℂ) d = d := hb.eq _ _
  have his : (starRingEnd ℂ) d⁻¹ = d⁻¹ := by rw [map_inv₀, hds]
  let q := d⁻¹ • rightTensorForm b v₀
  have hq : q.IsSymm := by
    refine ⟨fun w w' => ?_⟩
    change (starRingEnd ℂ) (d⁻¹ * b (v₀ ⊗ₜ[ℂ] w) (v₀ ⊗ₜ[ℂ] w')) =
      d⁻¹ * b (v₀ ⊗ₜ[ℂ] w') (v₀ ⊗ₜ[ℂ] w)
    rw [map_mul, his, hb.eq]
  let G : Y.InvariantHermitianForm := ⟨q, hq, (by
    intro k w w'
    change d⁻¹ * b (v₀ ⊗ₜ[ℂ] Y.actAtRealPoint k w)
      (v₀ ⊗ₜ[ℂ] Y.actAtRealPoint k w') = d⁻¹ * b (v₀ ⊗ₜ[ℂ] w) (v₀ ⊗ₜ[ℂ] w')
    rw [hK₂]), (by
    intro z w w'
    change d⁻¹ * b (v₀ ⊗ₜ[ℂ] Y.lieAction (1 ⊗ₜ[ℝ] z) w) (v₀ ⊗ₜ[ℂ] w') +
      d⁻¹ * b (v₀ ⊗ₜ[ℂ] w) (v₀ ⊗ₜ[ℂ] Y.lieAction (1 ⊗ₜ[ℝ] z) w') = 0
    rw [← mul_add, hL₂, mul_zero])⟩
  have hG : G.toForm w₀ w₀ = 1 := inv_mul_cancel₀ hd
  refine ⟨H w₀, G, hH, ?_, ?_⟩
  · intro hz
    exact one_ne_zero (hG.symm.trans (by rw [hz]; rfl))
  · exact sesquilinear_tensor_factorization b (H w₀).toForm v₀ hd hprop

end ClassicalFPP.HarishChandraAction
