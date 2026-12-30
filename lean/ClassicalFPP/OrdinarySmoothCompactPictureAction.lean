import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SmoothCompactPicture
import ClassicalFPP.OrdinarySmoothCompactTransport

/-! The Lie action and every prescribed quotient in the compact realization. -/

noncomputable section
open CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped Manifold TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.CartanPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {C E H K R : Type u} [Group C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Group K] [TopologicalSpace K] [ChartedSpace H K]

local notation "g" => ℂ ⊗[ℝ] g₀

theorem action_of_smooth_compact_picture
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    (IK : ModelWithCorners ℝ E H) (i₀ : C →* K)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (ξ : C →* WithConv (B →ₐ[ℂ] ℂ))
    (h : P.HasSmoothCompactPicture M N χ Z IK i₀ ε ξ)
    (b : GroupLieAlgebra IK K →ₗ[ℝ] g₀)
    (a : R → g₀) (ha : ∀ Y, (1 : ℂ) ⊗ₜ[ℝ] a Y ∈ N.parabolicData.parabolic)
    (d : R → ℂ)
    (hd : ∀ Y, let p : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] a Y, ha Y⟩; d Y = N.halfDensity.differential p + χ.differential p) :
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    let π := (pointRepresentation S.coaction).comp ε
    let σ := (pointRepresentation Z.coaction).comp ξ
    let W := smoothLocallyFinitePart IK (coind i₀ σ)
    let _ : AddCommGroup W.toSubmodule := Submodule.addCommGroup (R := ℂ) W.toSubmodule
    ∀ (hπ : IsSmoothLocallyFinite (I := IK) π)
      (_ : ∀ Y x, S.action (1 ⊗ₜ[ℝ] b Y) x = smoothLocallyFiniteDifferential hπ Y x),
    ∃ (e : Representation.Equiv π W.toRepresentation)
      (Γ : g →ₗ⁅ℂ⁆ Module.End ℂ W.toSubmodule),
      (∀ x k, (e x).val.val k = N.parameterEvaluation P.preservesBracket χ Z (π k x)) ∧
      (∀ Y x, e (S.action Y x) = Γ Y (e x)) ∧
      (∀ k Y w, W.toRepresentation k (Γ Y w) =
        Γ (atPoint (ε k).ofConv P.pairCoordinates.adjoint Y) (W.toRepresentation k w)) ∧
      (∀ Y w, Γ (1 ⊗ₜ[ℝ] b Y) w =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := IK) (coind i₀ σ)) Y w) ∧
      (∀ (Y : R) (w : W.toSubmodule),
        let p : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] a Y, ha Y⟩
        (Γ p.val w).val.val 1 =
          Z.action (N.parabolicData.projection p) (w.val.val 1) +
            d Y • (w.val.val 1)) ∧
      ∀ (Q : Representations P.pairCoordinates) (q : S ⟶ Q)
        (_ : Function.Surjective (Representations.linearMap q)),
        ∃ q' : W.toRepresentation.IntertwiningMap ((pointRepresentation Q.coaction).comp ε),
          Function.Surjective q' ∧ (∀ Y w, q' (Γ Y w) = Q.action Y (q' w)) ∧
            ∀ x, q' (e x) = Representations.linearMap q x := by
  intro S π σ W _ hπ₀ hK
  refine Exists.elim h fun E hE₀ ↦ ?_
  have hE := hE₀.1
  have heval := hE₀.2
  let e : Representation.Equiv π W.toRepresentation := E.ofBijective hE
  let ev := N.parameterEvaluation P.preservesBracket χ Z
  have he₁ (x : S.V) : (e x).val.val 1 = ev x := by
    have hπ : π 1 x = x :=
      congrArg (fun L : Module.End ℂ S.V ↦ L x) (map_one π)
    exact (heval x 1).trans (congrArg ev hπ)
  let pY (Y : R) : N.parabolicData.parabolic :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] a Y, ha Y⟩
  let Δ (Y : R) : Module.End ℂ Z.V :=
    Z.action (N.parabolicData.projection (pY Y)) +
      d Y • LinearMap.id
  have hpar (Y : R) (x : S.V) :
      ev (S.action (1 ⊗ₜ[ℝ] a Y) x) = Δ Y (ev x) := by
    have hscalar : d Y =
        N.halfDensity.differential (pY Y) + χ.differential (pY Y) :=
      hd Y
    have h := N.parameterEvaluation_action P.preservesBracket χ Z (pY Y) x
    change ev (S.action (pY Y).val x) =
      Z.action (N.parabolicData.projection (pY Y)) (ev x) +
        d Y • ev x
    exact h.trans (congrArg
      (fun z : ℂ ↦ Z.action (N.parabolicData.projection (pY Y)) (ev x) + z • ev x)
      hscalar.symm)
  have htransport := OrdinaryInduction.exists_smoothCompactLieAction
    (P := P) (IK := IK) S i₀ σ ε ev b a Δ hpar hπ₀ hK e he₁
  refine htransport.elim fun Γ hΓ ↦ ?_
  refine ⟨e, Γ, heval, hΓ.1, hΓ.2.1, hΓ.2.2.1, ?_, hΓ.2.2.2.2⟩
  intro Y w p
  exact hΓ.2.2.2.1 Y w

end ClassicalFPP.CartanPair
