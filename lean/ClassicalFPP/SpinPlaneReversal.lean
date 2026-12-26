import ClassicalFPP.SpinGenuineWeights

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "Planes" => (Fin 2 ⊕ Fin (Fintype.card (Fin (n + 1)) - 2)) ≃ Fin (n + 1)

/-- Flipping one plane axis and one complementary axis reverses the entire lifted rotation. -/
theorem exists_compact_plane_reverser (hn : 2 ≤ n) (e : Planes) :
    ∃ q : L, ∀ t, q * typeACoveredCompactPlaneRotation C hp e t * q⁻¹ =
      typeACoveredCompactPlaneRotation C hp e (-t) := by
  classical
  let j : Fin (Fintype.card (Fin (n + 1)) - 2) := ⟨0, by simp; omega⟩
  let a := e (.inl 0)
  let b := e (.inl 1)
  let c := e (.inr j)
  have hab : a ≠ b := fun he ↦
    (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (e.injective he))
  have hca : c ≠ a := e.injective.ne (by simp)
  have hcb : c ≠ b := e.injective.ne (by simp)
  let d : determinantOneDiagonalSigns (Fin (n + 1)) :=
    ⟨Pi.mulSingle a (-1 : ℤˣ) * Pi.mulSingle c (-1 : ℤˣ), by
      change (∏ k, Pi.mulSingle (M := fun _ : Fin (n + 1) ↦ ℤˣ) a (-1) k *
        Pi.mulSingle (M := fun _ : Fin (n + 1) ↦ ℤˣ) c (-1) k) = 1
      rw [Finset.prod_mul_distrib]
      simp⟩
  have hd : d.val a ≠ d.val b := by
    change Pi.mulSingle (M := fun _ : Fin (n + 1) ↦ ℤˣ) a (-1) a *
      Pi.mulSingle (M := fun _ : Fin (n + 1) ↦ ℤˣ) c (-1) a ≠
      Pi.mulSingle (M := fun _ : Fin (n + 1) ↦ ℤˣ) a (-1) b *
      Pi.mulSingle (M := fun _ : Fin (n + 1) ↦ ℤˣ) c (-1) b
    simp [Pi.mulSingle_apply, hab, hab.symm, hca, hca.symm, hcb, hcb.symm]
  have hg (t : ℝ) : diagonalSignsToSpecialOrthogonal d * typeACompactPlaneRotation e t *
      (diagonalSignsToSpecialOrthogonal d)⁻¹ = typeACompactPlaneRotation e (-t) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    have h := typeA_planeRotation_mul_signs e d t
    change diagonalSignsToSpecialOrthogonal d * typeACompactPlaneRotation e t =
      typeACompactPlaneRotation e (if d.val a = d.val b then t else -t) *
        diagonalSignsToSpecialOrthogonal d at h
    rwa [if_neg hd] at h
  obtain ⟨q, hq⟩ := C.surjective (diagonalSignsToSpecialOrthogonal d)
  let γ := typeACoveredCompactPlaneRotation C hp e
  let η : ℝ → L := fun t ↦ γ (-t)
  have hleft : Continuous (fun t : ℝ ↦ q * γ t * q⁻¹) :=
    (continuous_const.mul γ.continuous).mul continuous_const
  have hright : Continuous η := γ.continuous.comp continuous_neg
  have hproj : (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) ∘
      (fun t : ℝ ↦ q * γ t * q⁻¹) = C.proj ∘ η := by
    funext t
    simp only [Function.comp_apply, map_mul, map_inv, hq, η, γ,
      typeACoveredCompactPlaneRotation_proj]
    exact hg t
  have hzero : q * γ 0 * q⁻¹ = η 0 := by
    simp [γ, η, typeACoveredCompactPlaneRotation_zero]
  have hc := hp.eq_of_comp_eq hleft hright hproj (0 : ℝ) hzero
  exact ⟨q, fun t ↦ congrFun hc t⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V)
  (hρ : IsCompactSpinSmooth C hp hV ρ)

/-- The actual compact-plane spectrum is invariant under negation in dimension at least three. -/
theorem compact_plane_hasEigenvalue_neg (hn : 2 ≤ n) (e : Planes) (u : ℂ)
    (hu : (compactPlaneWeightOperator C hp hV ρ hρ e).HasEigenvalue u) :
    (compactPlaneWeightOperator C hp hV ρ hρ e).HasEigenvalue (-u) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let γ := typeACoveredCompactPlaneRotation C hp e
  have hγ := contMDiff_typeACoveredCompactPlaneRotation C hp e
  have h0 := typeACoveredCompactPlaneRotation_zero C hp e
  obtain ⟨q, hq⟩ := exists_compact_plane_reverser C hp hn e
  let A := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom q)
  obtain ⟨v, hv⟩ := hu.exists_hasEigenvector
  have ht (t : ℝ) (w : V) : A (ρ (γ t) w) = ρ (γ (-t)) (A w) := by
    change (ρ q * ρ (γ t)) w = (ρ (γ (-t)) * ρ q) w
    rw [← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.mp (hq t)]
  have hd := imaginaryFiniteRepresentationDifferential_intertwines_of_curves hV hV ρ ρ hρ hρ
    γ (fun t ↦ γ (-t)) hγ (hγ.comp contMDiff_id.neg) h0 (by simpa only [neg_zero] using h0)
    A.toLinearMap ht v
  rw [rootCompactGenerator_reverse γ hγ h0, imaginaryFiniteRepresentationDifferential_neg,
    LinearMap.neg_apply] at hd
  change A (compactPlaneWeightOperator C hp hV ρ hρ e v) =
    -(compactPlaneWeightOperator C hp hV ρ hρ e (A v)) at hd
  rw [hv.apply_eq_smul, map_smul] at hd
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := A v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · simpa only [neg_neg, neg_smul] using (congrArg Neg.neg hd).symm
  · intro he
    exact hv.2 (A.injective (he.trans (map_zero A).symm))

end ClassicalFPP.SpinClifford
