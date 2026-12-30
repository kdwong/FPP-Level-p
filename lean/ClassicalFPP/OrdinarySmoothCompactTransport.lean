import ClassicalFPP.ClassicalGroup
import ClassicalFPP.PairTensor
import ClassicalFPP.CompactInductionMaps
import ClassicalFPP.RetainedSmoothLocallyFiniteDifferential
import ClassicalFPP.OrdinarySmoothQuotientTransport

/-! Transport of the algebraic action onto the smooth compact realization. -/

noncomputable section

open CategoryTheory WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped Manifold TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace ClassicalFPP.OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {E H K C V B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IK : ModelWithCorners ℝ E H} [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [Group C] [AddCommGroup V] [Module ℂ V]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀

/-- Let a rational compact module and its smooth compact realization be identified
by evaluation on compact translates. If the algebraic action satisfies the
normalized inducing identity at the parabolic tangent and agrees with the compact
differential, the smooth compact realization carries the corresponding Lie action.
Its parabolic evaluation, compact differential, and covariance are preserved by
this identification, as is each prescribed quotient. -/
theorem exists_smoothCompactLieAction
    (X : Representations.{u} P.pairCoordinates)
    (iK : C →* K) (ρ : Representation ℂ C V)
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (ev : X.V →ₗ[ℂ] V)
    (b : GroupLieAlgebra IK K →ₗ[ℝ] g₀)
    (a : B → g₀) (δ : B → Module.End ℂ V)
    (hP : ∀ Y x, ev (X.action (1 ⊗ₜ[ℝ] a Y) x) = δ Y (ev x)) :
    let π := (pointRepresentation X.coaction).comp κ
    let W := smoothLocallyFinitePart IK (coind iK ρ)
    let _ : AddCommGroup W.toSubmodule := Submodule.addCommGroup (R := ℂ) W.toSubmodule
    ∀ (hπ : IsSmoothLocallyFinite (I := IK) π)
      (_hK : ∀ Y x, X.action (1 ⊗ₜ[ℝ] b Y) x = smoothLocallyFiniteDifferential hπ Y x)
      (e : Representation.Equiv π W.toRepresentation),
      (∀ x, (e x).val.val 1 = ev x) →
      ∃ Γ : g →ₗ⁅ℂ⁆ Module.End ℂ W.toSubmodule,
        (∀ Y x, e (X.action Y x) = Γ Y (e x)) ∧
        (∀ k Y w, W.toRepresentation k (Γ Y w) =
          Γ (atPoint (κ k).ofConv P.pairCoordinates.adjoint Y) (W.toRepresentation k w)) ∧
        (∀ Y w, Γ (1 ⊗ₜ[ℝ] b Y) w =
          smoothLocallyFiniteDifferential
            (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind iK ρ)) Y w) ∧
        (∀ Y w, (Γ (1 ⊗ₜ[ℝ] a Y) w).val.val 1 = δ Y (w.val.val 1)) ∧
        ∀ (Q : Representations P.pairCoordinates) (q : X ⟶ Q)
          (_ : Function.Surjective (Representations.linearMap q)),
          ∃ q' : W.toRepresentation.IntertwiningMap ((pointRepresentation Q.coaction).comp κ),
            Function.Surjective q' ∧ (∀ Y w, q' (Γ Y w) = Q.action Y (q' w)) ∧
              ∀ x, q' (e x) = Representations.linearMap q x := by
  intro π W _ hπ hK e he
  let Γ := e.toLinearEquiv.lieConj.toLieHom.comp X.action
  have hΓ (Y : g) (x : X.V) : e (X.action Y x) = Γ Y (e x) := by
    change e (X.action Y x) = e (X.action Y (e.toLinearEquiv.symm (e.toLinearEquiv x)))
    rw [e.toLinearEquiv.symm_apply_apply]
  have hcov (k : K) (x : X.V) : W.toRepresentation k (e x) = e (π k x) :=
    DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' k) x |>.symm
  refine ⟨Γ, hΓ, ?_, ?_, ?_, ?_⟩
  · intro k Y w
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective w
    let z := atPoint (κ k).ofConv P.pairCoordinates.adjoint Y
    calc
      _ = W.toRepresentation k (e (X.action Y x)) := congrArg _ (hΓ Y x).symm
      _ = e (π k (X.action Y x)) := hcov k _
      _ = e (X.action z (π k x)) := congrArg e (X.atPoint_action (κ k).ofConv Y x)
      _ = Γ z (W.toRepresentation k (e x)) :=
        (hΓ z _).trans (congrArg (Γ z) (hcov k x).symm)
  · intro Y w
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective w
    exact ((hΓ (1 ⊗ₜ[ℝ] b Y) x).symm.trans (congrArg e (hK Y x))).trans
      (smoothLocallyFiniteDifferential_natural hπ
        (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind iK ρ))
        e.toIntertwiningMap Y x)
  · intro Y w
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective w
    calc
      _ = (e (X.action (1 ⊗ₜ[ℝ] a Y) x)).val.val 1 :=
        congrArg (fun w : W.toSubmodule ↦ w.val.val 1) (hΓ (1 ⊗ₜ[ℝ] a Y) x).symm
      _ = ev (X.action (1 ⊗ₜ[ℝ] a Y) x) := he _
      _ = δ Y (ev x) := hP Y x
      _ = _ := congrArg (δ Y) (he x).symm
  · intro Q q hq
    exact prescribedQuotient_through_smoothComparison X Q κ W.toRepresentation Γ.toLinearMap e hΓ q hq

end ClassicalFPP.OrdinaryInduction
