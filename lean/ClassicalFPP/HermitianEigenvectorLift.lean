import ClassicalFPP.InvariantOrthogonalProjection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Joint eigenvectors lift through equivariant quotients with self-adjoint source actions. -/

noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace ClassicalFPP

/-- Orthogonal projection away from the kernel constructs a genuine
simultaneous eigenvector above every nonzero joint eigenvector of an
equivariant quotient. Only the source carries a Hermitian structure. -/
theorem exists_joint_eigenvector_lift_of_selfAdjoint_quotient
    {I V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (A : I → Module.End ℂ V) (B : I → Module.End ℂ W)
    (hA : ∀ i, ∀ x y : V, ⟪A i x, y⟫_ℂ = ⟪x, A i y⟫_ℂ)
    (f : V →ₗ[ℂ] W) (hf : Function.Surjective f)
    (hcomm : ∀ i x, f (A i x) = B i (f x))
    (χ : I → ℂ) (w : W) (hw : w ≠ 0)
    (hweight : ∀ i, B i w = χ i • w) :
    ∃ v : V, v ≠ 0 ∧ f v = w ∧ ∀ i, A i v = χ i • v := by
  let K := f.ker
  let Q : Module.End ℂ V := LinearMap.id - K.starProjection.toLinearMap
  have hstable (i : I) (x : V) (hx : x ∈ K) : A i x ∈ K := by
    change f (A i x) = 0
    have hx' : f x = 0 := hx
    rw [hcomm, hx', (B i).map_zero]
  have hPcomm (i : I) (x : V) : K.starProjection (A i x) = A i (K.starProjection x) :=
    invariant_submodule_starProjection_commutes K (A i) (A i) (hA i)
      (hstable i) (hstable i) x
  have hQcomm (i : I) (x : V) : Q (A i x) = A i (Q x) := by
    change A i x - K.starProjection (A i x) = A i (x - K.starProjection x)
    rw [hPcomm, (A i).map_sub]
  have hQker (x : V) (hx : x ∈ K) : Q x = 0 := by
    change x - K.starProjection x = 0
    exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr hx).symm
  obtain ⟨x, hx⟩ := hf w
  have hPx : f (K.starProjection x) = 0 := K.starProjection_apply_mem x
  have hfx : f (Q x) = w := by
    change f (x - K.starProjection x) = w
    rw [f.map_sub, hx, hPx, sub_zero]
  refine ⟨Q x, fun hz ↦ hw (hfx.symm.trans ((congrArg f hz).trans f.map_zero)), hfx, ?_⟩
  intro i
  have hdiff : A i x - χ i • x ∈ K := by
    change f (A i x - χ i • x) = 0
    simp only [map_sub, map_smul, hcomm i x, hx, hweight i, sub_self]
  have hz : Q (A i x) - χ i • Q x = 0 := by
    simpa only [map_sub, map_smul] using hQker _ hdiff
  rw [hQcomm] at hz
  exact sub_eq_zero.mp hz

end ClassicalFPP
