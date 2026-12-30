import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SmoothCompactPicture
import ClassicalFPP.OrdinarySmoothCompactPictureAction

/-! Compact realization with specified Lie differential and quotients. -/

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

/-- An equivalence intertwining both actions and evaluating on the prescribed
real tangent, together with the induced maps on all surjective quotients. -/
abbrev HasSmoothCompactAction
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    (IK : ModelWithCorners ℝ E H) (i₀ : C →* K)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (ξ : C →* WithConv (B →ₐ[ℂ] ℂ))
    (b : GroupLieAlgebra IK K →ₗ[ℝ] g₀)
    (a : R → g₀) (ha : ∀ Y, (1 : ℂ) ⊗ₜ[ℝ] a Y ∈ N.parabolicData.parabolic)
    (d : R → ℂ) : Prop :=
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    let π := (pointRepresentation S.coaction).comp ε
    let σ := (pointRepresentation Z.coaction).comp ξ
    let W := smoothLocallyFinitePart IK (coind i₀ σ)
    let _ : AddCommGroup W.toSubmodule := Submodule.addCommGroup (R := ℂ) W.toSubmodule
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
            ∀ x, q' (e x) = Representations.linearMap q x

/-- It suffices to know the differential of compact translations uniformly
for the representations of the ambient pair. -/
theorem hasSmoothCompactAction_of_picture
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
    (hd : ∀ Y, let p : N.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] a Y, ha Y⟩; d Y = N.halfDensity.differential p + χ.differential p)
    (hs : ∀ X : Representations.{u} P.pairCoordinates,
      IsSmoothLocallyFinite (I := IK) ((pointRepresentation X.coaction).comp ε))
    (hk : ∀ (X : Representations.{u} P.pairCoordinates) Y x,
      X.action (1 ⊗ₜ[ℝ] b Y) x = smoothLocallyFiniteDifferential (hs X) Y x) :
    P.HasSmoothCompactAction M N χ Z IK i₀ ε ξ b a ha d :=
  action_of_smooth_compact_picture P M N χ Z IK i₀ ε ξ h b a ha d hd
    (hs _) (hk _)

end ClassicalFPP.CartanPair
