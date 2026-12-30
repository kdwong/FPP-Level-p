import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.ClassicalGroup
import ClassicalFPP.PointRepresentation
import ClassicalFPP.CompactInducedLieAction

/-! Comparison of evaluated Lie actions in ordinary and smooth compact induction. -/

noncomputable section

open LieAlgebra Representation Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Manifold

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

universe u

variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing l] [LieAlgebra ℂ l] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic

/-- Suppose the real parabolic and compact tangents span the ambient
tangent space. If the normalized inducing differential on the
parabolic and the compact type differential coincide in the two
realizations, compact embeddings with the same evaluation at the
identity also have equal evaluations after the ambient Lie action. -/
theorem parameterEvaluation_eq_smoothCompactLieEvaluation
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
    {E H K C gP U : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IK : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [Group C] [AddCommGroup gP] [Module ℝ gP] [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (iK : C →* K) (ρ : Representation ℂ C Z.V) (μ : Representation ℂ K U)
    (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ)
    (α : Representation ℂ K g)
    (a : gP →ₗ[ℝ] g₀) (b : GroupLieAlgebra IK K →ₗ[ℝ] g₀)
    (ap : gP → p) (bp : GroupLieAlgebra IK K → AlgebraicGroupLieAlgebra ℂ A)
    (hap : ∀ Y, (1 : ℂ) ⊗ₜ[ℝ] a Y = (ap Y).val)
    (hbp : ∀ V, (1 : ℂ) ⊗ₜ[ℝ] b V = P.inclusion (bp V))
    (hs : Function.Surjective (a.coprod b))
    (δ : (ℂ ⊗[ℝ] gP) →ₗ[ℂ] Module.End ℂ Z.V)
    (hδ : ∀ (Y : gP) (z : Z.V), δ (1 ⊗ₜ[ℝ] Y) z =
      Z.action (N.parabolicData.projection (ap Y)) z +
        (N.halfDensity.differential (ap Y) + χ.differential (ap Y)) • z)
    (c : TauCeti.Comodule ℂ A U)
    (hc : ∀ V (u : U), finiteRepresentationDifferential inferInstance μ hμ V u =
      (letI := c; coactComponent (tangentFunctional A (bp V)) u))
    (Γ : g →ₗ[ℂ] Module.End ℂ (smoothLocallyFinitePart IK (coind iK ρ)).toSubmodule)
    (hΓ : CompactSections.IsCompactInducedLieAction (IK := IK) iK ρ α a b δ Γ)
    (T : μ.IntertwiningMap (smoothLocallyFinitePart IK (coind iK ρ)).toRepresentation) :
    let X := (N.parameterFunctor χ P.preservesBracket).obj Z
    let ε := N.parameterEvaluation P.preservesBracket χ Z
    letI := c
    letI := X.coaction
    ∀ (f : Hom ℂ A U X.V), (∀ u, ε (f u) = (T u).val.val 1) →
      ∀ (Y : g) (u : U), ε (X.action Y (f u)) = (Γ Y (T u)).val.val 1 := by
  intro X ε f he
  let _ := c
  let _ := X.coaction
  have hpa (Y : gP) (u : U) :
      ε (X.action (1 ⊗ₜ[ℝ] a Y) (f u)) = (Γ (1 ⊗ₜ[ℝ] a Y) (T u)).val.val 1 := by
    rw [hΓ.2.2, hap Y]
    rw [show ε (X.action (ap Y).val (f u)) =
      Z.action (N.parabolicData.projection (ap Y)) (ε (f u)) +
        (N.halfDensity.differential (ap Y) + χ.differential (ap Y)) • ε (f u) from
      N.parameterEvaluation_action P.preservesBracket χ Z (ap Y) (f u)]
    rw [he, hδ]
  have hka (V : GroupLieAlgebra IK K) (u : U) :
      ε (X.action (1 ⊗ₜ[ℝ] b V) (f u)) = (Γ (1 ⊗ₜ[ℝ] b V) (T u)).val.val 1 := by
    rw [hΓ.2.1, hbp, X.differential]
    rw [RationalComodule.differential_natural (bp V) f u]
    have hn := smoothLocallyFiniteDifferential_natural_of_finite inferInstance hμ
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind iK ρ)) T V u
    rw [← hn, hc, he]
  have hr (Y : g₀) (u : U) :
      ε (X.action (1 ⊗ₜ[ℝ] Y) (f u)) = (Γ (1 ⊗ₜ[ℝ] Y) (T u)).val.val 1 := by
    obtain ⟨⟨Yp, Yk⟩, hY⟩ := hs Y
    change a Yp + b Yk = Y at hY
    rw [← hY, TensorProduct.tmul_add]
    simp only [map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) (hpa Yp u) (hka Yk u)
  intro Y u
  induction Y using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply] <;> rfl
  | tmul z Y =>
    rw [show z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) by simp [TensorProduct.smul_tmul']]
    simp only [map_smul, LinearMap.smul_apply]
    exact congrArg (z • ·) (hr Y u)
  | add Y W hY hW =>
    simp only [map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) hY hW

/-- A compact comparison preserving evaluation also preserves the ambient Lie action
when the compact differential, the normalized inducing differential, and the adjoint
action on the tangent algebra coincide in the two realizations. -/
theorem parameterSmoothCompactComparison_intertwines
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
    {E H K C gP : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IK : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [Group C] [AddCommGroup gP] [Module ℝ gP]
    (iK : C →* K) (ρ : Representation ℂ C Z.V)
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (α : Representation ℂ K g)
    (hα : ∀ k Y, α k Y = RationalComodule.atPoint (κ k).ofConv P.pairCoordinates.adjoint Y)
    (a : gP →ₗ[ℝ] g₀) (b : GroupLieAlgebra IK K →ₗ[ℝ] g₀)
    (ap : gP → p) (hap : ∀ Y, (1 : ℂ) ⊗ₜ[ℝ] a Y = (ap Y).val)
    (hs : Function.Surjective (a.coprod b))
    (δ : (ℂ ⊗[ℝ] gP) →ₗ[ℂ] Module.End ℂ Z.V)
    (hδ : ∀ (Y : gP) (z : Z.V), δ (1 ⊗ₜ[ℝ] Y) z =
      Z.action (N.parabolicData.projection (ap Y)) z +
        (N.halfDensity.differential (ap Y) + χ.differential (ap Y)) • z)
    (Γ : g →ₗ[ℂ] Module.End ℂ (smoothLocallyFinitePart IK (coind iK ρ)).toSubmodule)
    (hΓ : CompactSections.IsCompactInducedLieAction (IK := IK) iK ρ α a b δ Γ) :
    let X := (N.parameterFunctor χ P.preservesBracket).obj Z
    let ε := N.parameterEvaluation P.preservesBracket χ Z
    let π : Representation ℂ K X.V := (RationalComodule.pointRepresentation X.coaction).comp κ
    let W := smoothLocallyFinitePart IK (coind iK ρ)
    ∀ (hπ : IsSmoothLocallyFinite (I := IK) π)
      (hcompact : ∀ Y x, X.action (1 ⊗ₜ[ℝ] b Y) x = smoothLocallyFiniteDifferential hπ Y x)
      (F : π.IntertwiningMap W.toRepresentation),
      (∀ x, (F x).val.val 1 = ε x) →
      ∀ Y x, F (X.action Y x) = Γ Y (F x) := by
  intro X ε π W hπ hcompact F hF
  have he (Y : g) (x : X.V) : ε (X.action Y x) = (Γ Y (F x)).val.val 1 := by
    have hp (Y : gP) :
        ε (X.action (1 ⊗ₜ[ℝ] a Y) x) = (Γ (1 ⊗ₜ[ℝ] a Y) (F x)).val.val 1 := by
      rw [hΓ.2.2, hF, hδ, hap]
      exact N.parameterEvaluation_action P.preservesBracket χ Z (ap Y) x
    have hk (Y : GroupLieAlgebra IK K) :
        ε (X.action (1 ⊗ₜ[ℝ] b Y) x) = (Γ (1 ⊗ₜ[ℝ] b Y) (F x)).val.val 1 := by
      rw [hcompact, hΓ.2.1, ← smoothLocallyFiniteDifferential_natural hπ
        (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind iK ρ)) F, hF]
    have hr (Y : g₀) :
        ε (X.action (1 ⊗ₜ[ℝ] Y) x) = (Γ (1 ⊗ₜ[ℝ] Y) (F x)).val.val 1 := by
      obtain ⟨⟨Yp, Yk⟩, hY⟩ := hs Y
      change a Yp + b Yk = Y at hY
      rw [← hY, TensorProduct.tmul_add]
      simp only [map_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) (hp Yp) (hk Yk)
    induction Y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply] <;> rfl
    | tmul z Y =>
      rw [show z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) by simp [TensorProduct.smul_tmul']]
      simp only [map_smul, LinearMap.smul_apply]
      exact congrArg (z • ·) (hr Y)
    | add U Y hU hY =>
      simp only [map_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) hU hY
  have hcov (k : K) (Y : g) (x : X.V) :
      π k (X.action Y x) = X.action (α k Y) (π k x) := by
    rw [hα]
    exact X.atPoint_action (κ k).ofConv Y x
  have heval (k : K) (f : W.toSubmodule) :
      (W.toRepresentation k f).val.val 1 = f.val.val k := by
    change f.val.val (1 * k) = f.val.val k
    rw [one_mul]
  intro Y x
  apply Subtype.ext
  apply Subtype.ext
  funext k
  calc
    _ = (W.toRepresentation k (F (X.action Y x))).val.val 1 := (heval _ _).symm
    _ = ε (π k (X.action Y x)) := by rw [← F.isIntertwining π W.toRepresentation, hF]
    _ = (Γ (α k Y) (F (π k x))).val.val 1 := by rw [hcov, he]
    _ = _ := by rw [F.isIntertwining π W.toRepresentation, ← hΓ.1, heval]

end ClassicalFPP.OrdinaryInduction.NormalizedData
