import SharedGK.Modules.Basic
import ClassicalFPP.CoinducedSections
import ClassicalFPP.IsotypicProjection
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

variable {K M F V E : Type*} [Group K] [Group M]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E]

/-- On a full isotypic subrepresentation, a compact section map vanishes
if and only if its evaluation at the identity vanishes. -/
theorem coinduced_isotypic_vanishing_iff
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
    (i : M →* K) (σ : Representation ℂ M E) (T : ρ.IntertwiningMap (coind i σ)) :
    (∀ x : isotypic τ ρ, (T x).val 1 = 0) ↔ ∀ x : isotypic τ ρ, T x = 0 := by
  let j : (isotypicSubrepresentation τ ρ).toRepresentation.IntertwiningMap ρ :=
    ⟨(isotypic τ ρ).subtype, fun _ ↦ rfl⟩
  constructor
  · intro h x
    have he : T.comp j = 0 :=
      CompactSections.intertwiner_eq_of_evaluation i _ σ (fun v ↦ h v)
    exact DFunLike.congr_fun he x
  · intro h x
    rw [h x]
    rfl

/-- Nonzero compact evaluation on the detecting type yields a nonzero
projected action of a real Lie algebra element on a single lowest-type vector. -/
theorem exists_real_projected_action_ne_zero
    {g U : Type*} [AddCommGroup g] [Module ℝ g] [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ K F) (α : Representation ℂ K (ℂ ⊗[ℝ] g))
    (μ : Representation ℂ K U) (ρ : Representation ℂ K V)
    (T : (α.tprod μ).IntertwiningMap ρ) (P : V →ₗ[ℂ] isotypic τ ρ)
    (hP : ∀ x : isotypic τ ρ, P x = x)
    (ev : V →ₗ[ℂ] E) (h : ∃ x : isotypic τ (α.tprod μ), ev (T x) ≠ 0) :
    ∃ y : g, ∃ u : U, P (T (((1 : ℂ) ⊗ₜ[ℝ] y) ⊗ₜ[ℂ] u)) ≠ 0 := by
  by_contra! hz
  let D := P.comp T.toLinearMap
  have hD (x : (ℂ ⊗[ℝ] g) ⊗[ℂ] U) : D x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | add x z hx hz' => rw [map_add, hx, hz', add_zero]
    | tmul x u =>
      induction x using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, map_zero]
      | add x z hx hz' => rw [TensorProduct.add_tmul, map_add, hx, hz', add_zero]
      | tmul c y =>
        have hc : c ⊗ₜ[ℝ] y = c • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hc, ← TensorProduct.smul_tmul' (R := ℂ) c ((1 : ℂ) ⊗ₜ[ℝ] y) u, map_smul,
          show D (((1 : ℂ) ⊗ₜ[ℝ] y) ⊗ₜ[ℂ] u) = 0 from hz y u, smul_zero]
  obtain ⟨x, hx⟩ := h
  have ht : T x ∈ isotypic τ ρ := intertwiner_mem_isotypic τ T x.property
  have he : P (T x) = 0 := hD x
  rw [hP ⟨T x, ht⟩] at he
  exact hx (by rw [show T x = 0 from congrArg Subtype.val he, map_zero])

/-- A nonzero evaluated detecting tensor yields a nonzero coefficient
between the lowest and detecting isotypic spaces of the compact module. -/
theorem exists_real_detecting_coefficient_of_evaluated_tensor
    {g U : Type*} [AddCommGroup g] [Module ℝ g] [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ F]
    (τ : Representation ℂ K F) (α : Representation ℂ K (ℂ ⊗[ℝ] g))
    (μ : Representation ℂ K U) (ρ : Representation ℂ K V)
    [IsIrreducible τ] [IsSemisimpleRepresentation ρ]
    (j : μ.IntertwiningMap ρ) (D : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ V)
    (T : (α.tprod μ).IntertwiningMap ρ)
    (hT : ∀ X x, T (X ⊗ₜ[ℂ] x) = D X (j x))
    (ev : V →ₗ[ℂ] E) (h : ∃ x : isotypic τ (α.tprod μ), ev (T x) ≠ 0)
    (b : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hbp : ∀ x ≠ 0, 0 < (b x x).re) (hbi : ∀ k x y, b (τ k x) (τ k y) = b x y)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : H.IsSymm)
    (hp : ∀ x ≠ 0, 0 < (H x x).re) (hi : ∀ k x y, H (ρ k x) (ρ k y) = H x y) :
    ∃ (X : g) (u : isotypic μ ρ) (w : isotypic τ ρ),
      H w (D (1 ⊗ₜ[ℝ] X) u) ≠ 0 := by
  obtain ⟨p, hP, hOrth⟩ := exists_hermitian_isotypic_projection τ ρ b hb hbp hbi
  obtain ⟨X, x, hx⟩ := exists_real_projected_action_ne_zero τ α μ ρ T p.toLinearMap hP ev h
  rw [hT] at hx
  let v := D (1 ⊗ₜ[ℝ] X) (j x)
  let w := p v
  have hw : (w : V) ≠ 0 := fun hz ↦ hx (Subtype.ext hz)
  have hcoeff : H w v = H w w := by
    have h' := hOrth H hs hi w v
    rw [hP w] at h'
    exact h'
  refine ⟨X, ⟨j x, ⟨j ⊗ₜ[ℂ] x, rfl⟩⟩, w, ?_⟩
  change H w v ≠ 0
  rw [hcoeff]
  exact fun hz ↦ (ne_of_gt (hp w hw)) (congrArg Complex.re hz)

/-- An operator whose compact coefficient at each point is multiplied
by a real scalar is symmetric for the compact integral. -/
theorem moving_action_symmetric_of_compactIntegral
    [MeasurableSpace K] (ρ : Representation ℂ K V) (ev : V →ₗ[ℂ] E)
    (D : Module.End ℂ V) (s : K → ℂ)
    (hs : ∀ k, (starRingEnd ℂ) (s k) = s k)
    (he : ∀ k v, ev (ρ k (D v)) = s k • ev (ρ k v))
    (ν : MeasureTheory.Measure K) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : ∀ v w, H v w = ∫ k, b (ev (ρ k v)) (ev (ρ k w)) ∂ν) (v w : V) :
    H (D v) w = H v (D w) := by
  rw [hH, hH]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun k ↦ by
    change b (ev (ρ k (D v))) (ev (ρ k w)) = b (ev (ρ k v)) (ev (ρ k (D w)))
    rw [he, he, map_smulₛₗ, LinearMap.smul_apply, map_smul, hs]


/-- For a real deformation direction, scalar evaluation at the identity and
compact covariance imply that the moving operator is symmetric for the
integrated compact pairing. -/
theorem real_moving_action_symmetric
    {g : Type*} [MeasurableSpace K]
    (i : M →* K) (σ : Representation ℂ M E) (S : Subrepresentation (coind i σ))
    (D : g → Module.End ℂ S.toSubmodule) (a : K → g → g) (z : g → ℝ)
    (hcov : ∀ k Y f, S.toRepresentation k (D Y f) = D (a k Y) (S.toRepresentation k f))
    (he : ∀ Y f, (D Y f).val.val 1 = (z Y : ℂ) • f.val.val 1)
    (ν : MeasureTheory.Measure K)
    (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (H : S.toSubmodule →ₗ⋆[ℂ] S.toSubmodule →ₗ[ℂ] ℂ)
    (hH : ∀ f g, H f g = ∫ k, b (f.val.val k) (g.val.val k) ∂ν)
    (Y : g) (f g : S.toSubmodule) :
    H (D Y f) g = H f (D Y g) := by
  have hev (k : K) (s : S.toSubmodule) : (S.toRepresentation k s).val.val 1 = s.val.val k := by
    change s.val.val (1 * k) = s.val.val k
    rw [one_mul]
  have hD (k : K) (s : S.toSubmodule) : (D Y s).val.val k = (z (a k Y) : ℂ) • s.val.val k := by
    rw [← hev k (D Y s), hcov, he, hev]
  rw [hH, hH]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun k ↦ by
    change b ((D Y f).val.val k) (g.val.val k) = b (f.val.val k) ((D Y g).val.val k)
    rw [hD k f, hD k g, map_smulₛₗ, LinearMap.smul_apply, map_smul]
    simp
end ClassicalFPP
