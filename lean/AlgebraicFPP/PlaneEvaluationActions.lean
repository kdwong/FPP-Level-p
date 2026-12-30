import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePrincipalCriterion
import AlgebraicFPP.PlaneCircleBasis
import AlgebraicFPP.PlaneSpectralActions

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

open WithConv ClassicalFPP.RationalComodule
variable {n : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

open OrdinaryInduction SectionFour.RealPlane
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation] (N : NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "ev₀" => N.parameterEvaluation hP χ Z

/-- The principal series on the paired real axes and the discrete
factors on the other axes have invariant orientation classes.  The
two possible parities are determined by the product of the plane signs. -/
theorem actions_of_induction
    (hχ : (χ.value : B) = 1)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {m : ℕ} (j : Fin (m+1) → planeLie →ₗ⁅ℂ⁆ g)
    (ht : MeetsPlaneComponents N (fun i ↦ j i planeH))
    {d : Fin (m+1) → ℕ} (hd : ∀ i, 0 < d i)
    (hc : ∀ i k, i ≠ k → ∀ Y, ⁅j i planeH,j k Y⁆ = 0)
    (hs : ∀ X : g, ∃ u : Fin (m+1) → planeLie, ∀ i,
       ⁅j i planeH,X - ∑ k, j k (u k)⁆ = 0)
    (hn : ∀ p : A →ₐ[ℂ] ℂ, ∃ δ : Signs (m+1), ∀ i,
       atPoint p P.adjoint (j i planeH) = δ.val i • j i planeH)
    (v : PlaneSigns (m+1) × (Fin (m+1) → ℕ) → ((N.parameterFunctor χ hP).obj Z).V)
    (hv : ∀ u, v u ≠ 0) (hg : Submodule.span ℂ (Set.range v) = ⊤)
    (he : ∀ u i, ((N.parameterFunctor χ hP).obj Z).action (j i planeH) (v u) = frequency d u i • v u)
    (hp : ∀ i, d i = 1 → ∃ a b : N.parabolicData.parabolic,
      a.val = j i (planeE + planeF) ∧ b.val = j i (planeE - planeF - planeH) ∧
      Z.action (N.parabolicData.projection a) = 0 ∧
      Z.action (N.parabolicData.projection b) = 0 ∧
      N.halfDensity.differential a + χ.differential a = 1 ∧
      N.halfDensity.differential b + χ.differential b = 0) :
    ∃ e : Basis (PlaneSigns (m+1) × (Fin (m+1) → ℕ)) ℂ ((N.parameterFunctor χ hP).obj Z).V,
      PlaneActions ((N.parameterFunctor χ hP).obj Z) e ∧ ∀ u i, ((N.parameterFunctor χ hP).obj Z).action (j i planeH) (e u) = frequency d u i • e u := by
  have hi := joint_independence (fun i ↦ ((N.parameterFunctor χ hP).obj Z).action (j i planeH))
    (frequency d) (frequency_injective hd) v hv he
  let e : Basis (PlaneSigns (m+1) × (Fin (m+1) → ℕ)) ℂ ((N.parameterFunctor χ hP).obj Z).V :=
    Basis.mk hi hg.ge
  have hw (u i) : ((N.parameterFunctor χ hP).obj Z).action (j i planeH) (e u) = frequency d u i • e u := by
    simpa only [e,Basis.mk_apply] using he u i
  refine ⟨e,plane_actions_of_weights ((N.parameterFunctor χ hP).obj Z) j e hd hc hs hw ?_ ?_,hw⟩
  · intro i h
    obtain ⟨a,b,ha,hb,hza,hzb,hda,hdb⟩ := hp i h
    exact limit_of_principal N hP χ Z hχ hspan j ht e hd hw i a b ha hb hza hzb hda hdb
  · intro k
    obtain ⟨δ,hδ⟩ := hn (R.point k)
    exact ⟨δ,fun i ↦ (LinearMap.congr_fun (R.adjoint k).symm _).trans (hδ i)⟩

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
