import ClassicalFPP.SectionFourRankOneTransport

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
namespace ClassicalFPP.SectionFour.RankOne
open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "b" => rankOneCompactWeightVector

section Ordinary

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 1) ℝ) := isKilling_sp
private local instance :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin 1) ℝ) := isKilling_complexification

local notation "P" => originalSymplecticCartanPair 1
local notation "N" => originalZeroFinePrincipalData 1
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin 1) ℝ
local notation "C" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra 1

set_option maxHeartbeats 700000
set_option maxRecDepth 2600

private theorem of_compact_basis {G : Type} [LieRing G] [LieAlgebra ℂ G]
    {P₀ : GKCoordinates C G} [P₀.Presentation] (X Y : Representations.{0} P₀)
    (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (z : ℂ) (hz : 0 ≤ z.re)
    (ε : X.V →ₗ[ℂ] ℂ) (ε' : Y.V →ₗ[ℂ] ℂ)
    (hx₀ : ∃ e : (ℤ →₀ ℂ) ≃ₗ[ℂ] X.V, (∀ r, ε (e (b r)) = 1) ∧
      (rankOneNativeCompactCartan X.coaction).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a))
    (hy₀ : ∃ f : (ℤ →₀ ℂ) ≃ₗ[ℂ] Y.V, (∀ r, ε' (f (b r)) = 1) ∧
      (rankOneNativeCompactCartan Y.coaction).comp f.toLinearMap = f.toLinearMap.comp (rankOneCompactCartan a))
    (hε : ∀ r : ℤ, Function.Injective (ε.comp
      ((rankOneNativeCompactCartan X.coaction).eigenspace ((a+2*r : ℤ) : ℂ)).subtype)) :
    let H := rankOneNativeCompactCartan X.coaction
    let H' := rankOneNativeCompactCartan Y.coaction
    ∃ A : X.V →ₗ[ℂ] Y.V, Y.coact.comp A = (A.rTensor C).comp X.coact ∧
      (∀ r : ℤ, ∀ x ∈ H.eigenspace ((a + 2*r : ℤ) : ℂ), ε' (A x) = eigenvalue a z r * ε x) ∧
      ∀ j : planeLie →ₗ⁅ℂ⁆ G, Function.Surjective j →
        X.action (j planeH) = H → Y.action (j planeH) = H' →
        (∀ D : planeLie, D.val 1 0 = 0 → ε.comp (X.action (j D)) = ((z + 1) * D.val 0 0) • ε) →
        (∀ D : planeLie, D.val 1 0 = 0 → ε'.comp (Y.action (j D)) = ((-z + 1) * D.val 0 0) • ε') →
        X.Intertwines Y A := by
  intro H H'
  obtain ⟨e, he, hh⟩ := hx₀
  obtain ⟨f, hf, hh'⟩ := hy₀
  let A := transported a z e f
  have hk := transported_compact a z e f X.coaction Y.coaction hh hh'
  refine ⟨A, hk, ?_, ?_⟩
  · intro r x hx
    have hm : e (b r) ∈ H.eigenspace ((a + 2*r : ℤ) : ℂ) := by
      apply Module.End.mem_eigenspace_iff.mpr
      have ht := LinearMap.congr_fun hh (b r)
      change H (e (b r)) = e (rankOneCompactCartan a (b r)) at ht
      simpa only [rankOneCompactCartan_weightVector, map_smul] using ht
    have hi := hε r
    have hx' : x = ε x • e (b r) := by
      have hsub : (⟨x, hx⟩ : H.eigenspace ((a+2*r : ℤ) : ℂ)) =
          ⟨ε x • e (b r), Submodule.smul_mem _ _ hm⟩ := by
        apply hi
        change ε x = ε (ε x • e (b r))
        rw [map_smul, he r, smul_eq_mul, mul_one]
      exact congrArg Subtype.val hsub
    calc
      ε' (A x) = ε' (A (ε x • e (b r))) := congrArg (fun v ↦ ε' (A v)) hx'
      _ = _ := by
        change ε' (transported a z e f _) = _
        rw [map_smul, transported_apply, operator_apply, map_smul, map_smul, map_smul, hf r]
        simp [mul_comm]
  · intro j hj hj₁ hj₂ hp hp'
    refine ⟨?_, hk⟩
    intro D v
    obtain ⟨d, rfl⟩ := hj D
    exact transported_lie a z e f ha hz (X.action.comp j) (Y.action.comp j) ε ε'
      he hf (by change (X.action (j planeH)).comp _ = _; rw [hj₁]; exact hh)
      (by change (Y.action (j planeH)).comp _ = _; rw [hj₂]; exact hh') hp hp' d v

/-- On the actual ordinary principal series the formula gives a compact
intertwiner normalized by inducing evaluation. The two parabolic
differentials and the compact Cartan identification suffice for this
same operator to be a morphism of joint modules. -/
theorem ordinary_operator (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (z : ℂ) (hz : 0 ≤ z.re)
    (ν ν' : Module.Dual ℂ (Fin 1 → ℂ)) :
    let Z := rankOneFineSignModule a
    let X := (N).principal Z ν
    let Y := (N).principal Z ν'
    let ε : X.V →ₗ[ℂ] ℂ :=
      (N).induction.parameterEvaluation (P).preservesBracket ((N).split.character ν) Z
    let ε' : Y.V →ₗ[ℂ] ℂ :=
      (N).induction.parameterEvaluation (P).preservesBracket ((N).split.character ν') Z
    let H := rankOneNativeCompactCartan X.coaction
    let H' := rankOneNativeCompactCartan Y.coaction
    ∃ A : X.V →ₗ[ℂ] Y.V, Y.coact.comp A = (A.rTensor C).comp X.coact ∧
      (∀ r : ℤ, ∀ x ∈ H.eigenspace ((a + 2*r : ℤ) : ℂ), ε' (A x) = eigenvalue a z r * ε x) ∧
      ∀ j : planeLie →ₗ⁅ℂ⁆ g, Function.Surjective j →
        X.action (j planeH) = H → Y.action (j planeH) = H' →
        (∀ D : planeLie, D.val 1 0 = 0 → ε.comp (X.action (j D)) = ((z + 1) * D.val 0 0) • ε) →
        (∀ D : planeLie, D.val 1 0 = 0 → ε'.comp (Y.action (j D)) = ((-z + 1) * D.val 0 0) • ε') →
        X.Intertwines Y A := by
  intro Z X Y ε ε'
  exact of_compact_basis X Y a ha z hz ε ε'
    (rankOneOrdinaryCompact_exists_basis a ν) (rankOneOrdinaryCompact_exists_basis a ν')
    (fun r ↦ (rankOneOrdinaryCompact_weightEvaluation a (a + 2*r) ν).1)

end Ordinary

end ClassicalFPP.SectionFour.RankOne
