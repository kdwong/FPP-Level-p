import ClassicalFPP.CompactDeformationDetection
import Mathlib.Tactic.Abel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Representation
open scoped TensorProduct

namespace ClassicalFPP.SectionThree

variable {C K E : Type*} [Group C] [Group K] [AddCommGroup E] [Module ℂ E]

private local instance compactDirectionAddCommGroup
    (i : C →* K) (σ : Representation ℂ C E) (S : Subrepresentation (coind i σ)) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

/-- A real parameter direction on the parabolic tangent space gives a
real scalar evaluation for the moving compact action. The compact
differential is fixed, and the two real tangent images span. -/
theorem exists_real_moving_evaluation_of_parabolic_span
    {g p k : Type*} [AddCommGroup g] [Module ℝ g]
    [AddCommGroup p] [Module ℝ p] [AddCommGroup k] [Module ℝ k]
    (i : C →* K) (σ : Representation ℂ C E) (S : Subrepresentation (coind i σ))
    (Γ₀ Γ₁ : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ S.toSubmodule)
    (a : p →ₗ[ℝ] g) (b : k →ₗ[ℝ] g) (hspan : Function.Surjective (a.coprod b))
    (η : p →ₗ[ℝ] ℝ)
    (hparabolic : ∀ Y (f : S.toSubmodule),
      (Γ₁ (1 ⊗ₜ[ℝ] a Y) f).val.val 1 - (Γ₀ (1 ⊗ₜ[ℝ] a Y) f).val.val 1 =
        (η Y : ℂ) • f.val.val 1)
    (hcompact : ∀ Z, Γ₁ (1 ⊗ₜ[ℝ] b Z) = Γ₀ (1 ⊗ₜ[ℝ] b Z)) :
    ∃ z : g → ℝ, ∀ (Y : g) (f : S.toSubmodule),
      ((Γ₁ - Γ₀) (1 ⊗ₜ[ℝ] Y) f).val.val 1 = (z Y : ℂ) • f.val.val 1 := by
  let s : g → p × k := fun Y ↦ Classical.choose (hspan Y)
  have hs (Y : g) : a (s Y).1 + b (s Y).2 = Y := Classical.choose_spec (hspan Y)
  refine ⟨fun Y ↦ η (s Y).1, ?_⟩
  intro Y f
  change (Γ₁ (1 ⊗ₜ[ℝ] Y) f).val.val 1 - (Γ₀ (1 ⊗ₜ[ℝ] Y) f).val.val 1 = _
  conv_lhs => rw [← hs Y, TensorProduct.tmul_add, map_add, map_add]
  change ((Γ₁ (1 ⊗ₜ[ℝ] a (s Y).1) f).val.val 1 +
      (Γ₁ (1 ⊗ₜ[ℝ] b (s Y).2) f).val.val 1) -
    ((Γ₀ (1 ⊗ₜ[ℝ] a (s Y).1) f).val.val 1 +
      (Γ₀ (1 ⊗ₜ[ℝ] b (s Y).2) f).val.val 1) = _
  rw [hcompact]
  calc
    _ = (Γ₁ (1 ⊗ₜ[ℝ] a (s Y).1) f).val.val 1 -
        (Γ₀ (1 ⊗ₜ[ℝ] a (s Y).1) f).val.val 1 := by abel
    _ = _ := hparabolic (s Y).1 f

/-- The tensor action of the moving differential on a specified compact
type is a compact intertwiner by covariance. -/
def algebraicCompactDirectionTensorMap
    {g U V : Type*} [AddCommGroup g] [Module ℝ g] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (μ : Representation ℂ K U) (j : μ.IntertwiningMap ρ)
    (α : Representation ℂ K (ℂ ⊗[ℝ] g))
    (Δ : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ V)
    (hcov : ∀ k X f, ρ k (Δ X f) = Δ (α k X) (ρ k f)) :
    (α.tprod μ).IntertwiningMap ρ := by
  let B : (ℂ ⊗[ℝ] g) →ₗ[ℂ] U →ₗ[ℂ] V :=
    { toFun := fun X ↦ (Δ X).comp j.toLinearMap
      map_add' := by intro X Y; ext u; simp
      map_smul' := by intro c X; ext u; simp }
  refine ⟨TensorProduct.lift B, fun k ↦ LinearMap.ext fun x ↦ ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul X u =>
    change Δ (α k X) (j (μ k u)) = ρ k (Δ X (j u))
    rw [j.isIntertwining]
    exact (hcov k X (j u)).symm

/-- The moving tensor action on a compact subspace of coinduction. -/
def compactDirectionTensorMap
    {g U : Type*} [AddCommGroup g] [Module ℝ g] [AddCommGroup U] [Module ℂ U]
    (i : C →* K) (σ : Representation ℂ C E) (S : Subrepresentation (coind i σ))
    (μ : Representation ℂ K U) (j : μ.IntertwiningMap S.toRepresentation)
    (α : Representation ℂ K (ℂ ⊗[ℝ] g))
    (Δ : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ S.toSubmodule)
    (hcov : ∀ k X f, S.toRepresentation k (Δ X f) = Δ (α k X) (S.toRepresentation k f)) :
    (α.tprod μ).IntertwiningMap S.toRepresentation :=
  algebraicCompactDirectionTensorMap S.toRepresentation μ j α Δ hcov

/-- Hypothesis (D4), expressed by compact evaluation on the full
detecting isotypic space, gives a real Lie element and a nonzero matrix
coefficient. A real scalar evaluation and the compact integral also
prove the symmetry of the moving operator required in Theorem 3.12. -/
theorem exists_real_detecting_coefficient_of_compact_evaluation
    {g U F : Type*} [AddCommGroup g] [Module ℝ g]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [MeasurableSpace K]
    (i : C →* K) (σ : Representation ℂ C E) (S : Subrepresentation (coind i σ))
    [IsSemisimpleRepresentation S.toRepresentation]
    (τ : Representation ℂ K F) [IsIrreducible τ]
    (μ : Representation ℂ K U) (j : μ.IntertwiningMap S.toRepresentation)
    (α : Representation ℂ K (ℂ ⊗[ℝ] g))
    (Δ : (ℂ ⊗[ℝ] g) →ₗ[ℂ] Module.End ℂ S.toSubmodule)
    (hcovComplex : ∀ k X f,
      S.toRepresentation k (Δ X f) = Δ (α k X) (S.toRepresentation k f))
    (a : K → g → g) (z : g → ℝ)
    (hcov : ∀ k Y f, S.toRepresentation k (Δ (1 ⊗ₜ[ℝ] Y) f) =
      Δ (1 ⊗ₜ[ℝ] a k Y) (S.toRepresentation k f))
    (he : ∀ Y f, (Δ (1 ⊗ₜ[ℝ] Y) f).val.val 1 = (z Y : ℂ) • f.val.val 1)
    (ν : MeasureTheory.Measure K) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (H : S.toSubmodule →ₗ⋆[ℂ] S.toSubmodule →ₗ[ℂ] ℂ)
    (hs : H.IsSymm) (hpositive : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (hK : ∀ k x y, H (S.toRepresentation k x) (S.toRepresentation k y) = H x y)
    (hH : ∀ f g, H f g = ∫ k, b (f.val.val k) (g.val.val k) ∂ν)
    (bτ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hsτ : bτ.IsSymm)
    (hpτ : ∀ v, v ≠ 0 → 0 < (bτ v v).re)
    (hiτ : ∀ k x y, bτ (τ k x) (τ k y) = bτ x y)
    (hD4 : ∃ x : isotypic τ (α.tprod μ),
      (compactDirectionTensorMap i σ S μ j α Δ hcovComplex x).val.val 1 ≠ 0) :
    ∃ (Y : g) (u : isotypic μ S.toRepresentation) (w : isotypic τ S.toRepresentation),
      H w.val (Δ (1 ⊗ₜ[ℝ] Y) u.val) ≠ 0 ∧
        ∀ x y, H (Δ (1 ⊗ₜ[ℝ] Y) x) y = H x (Δ (1 ⊗ₜ[ℝ] Y) y) := by
  let T := compactDirectionTensorMap i σ S μ j α Δ hcovComplex
  let ev : S.toSubmodule →ₗ[ℂ] E :=
    { toFun := fun f ↦ f.val.val 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨Y, u, w, hne⟩ := exists_real_detecting_coefficient_of_evaluated_tensor
    τ α μ S.toRepresentation j Δ T (fun _ _ ↦ rfl) ev hD4 bτ hsτ hpτ hiτ H hs hpositive hK
  exact ⟨Y, u, w, hne, real_moving_action_symmetric i σ S (fun Z ↦ Δ (1 ⊗ₜ[ℝ] Z))
    a z hcov he ν b H hH Y⟩

end ClassicalFPP.SectionThree
