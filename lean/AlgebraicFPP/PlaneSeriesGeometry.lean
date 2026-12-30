import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvaluationActions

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

/-- A plane coefficient in the form occurring before the separation
of the limits of discrete series, on page 67.  The circle vectors
are required only to span.  No invariance of an orientation class
under the Lie algebra or the compact group is imposed. -/
def InducedPlanes {m : ℕ} (j : Fin (m+1) → planeLie →ₗ⁅ℂ⁆ g)
    (d : Fin (m+1) → ℕ) (Y : Representations.{0} P) : Prop :=
  ∃ (B l : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : LieRing l) (_ : LieAlgebra ℂ l)
    (L : GKCoordinates B l) (_ : L.Presentation) (N : NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (v : PlaneSigns (m+1) × (Fin (m+1) → ℕ) → Y.V),
    Y = (N.parameterFunctor χ hP).obj Z ∧
    (χ.value : B) = 1 ∧
    N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ ∧
    MeetsPlaneComponents N (fun i ↦ j i planeH) ∧
    (∀ i k, i ≠ k → ∀ X, ⁅j i planeH,j k X⁆ = 0) ∧
    (∀ X : g, ∃ u : Fin (m+1) → planeLie, ∀ i,
       ⁅j i planeH,X - ∑ k, j k (u k)⁆ = 0) ∧
    (∀ p : A →ₐ[ℂ] ℂ, ∃ δ : Signs (m+1), ∀ i,
       atPoint p P.adjoint (j i planeH) = δ.val i • j i planeH) ∧
    (∀ u, v u ≠ 0) ∧ Submodule.span ℂ (Set.range v) = ⊤ ∧
    (∀ u i, Y.action (j i planeH) (v u) = frequency d u i • v u) ∧
    (∀ i, d i = 1 → ∃ a b : N.parabolicData.parabolic,
      a.val = j i (planeE + planeF) ∧ b.val = j i (planeE - planeF - planeH) ∧
      Z.action (N.parabolicData.projection a) = 0 ∧
      Z.action (N.parabolicData.projection b) = 0 ∧
      N.halfDensity.differential a + χ.differential a = 1 ∧
      N.halfDensity.differential b + χ.differential b = 0)

theorem InducedPlanes.basis {m : ℕ} {j : Fin (m+1) → planeLie →ₗ⁅ℂ⁆ g}
    {d : Fin (m+1) → ℕ} {Y : Representations.{0} P}
    (h : InducedPlanes j d Y) (hd : ∀ i, 0 < d i) :
    ∃ e : Basis (PlaneSigns (m+1) × (Fin (m+1) → ℕ)) ℂ Y.V,
      PlaneActions Y e ∧ ∀ u i, Y.action (j i planeH) (e u) = frequency d u i • e u := by
  obtain ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,hP,χ,Z,v,rfl,hχ,hspan,ht,hc,hs,hn,hv,hg,he,hp⟩ := h
  exact actions_of_induction N hP χ Z hχ hspan j ht hd hc hs hn v hv hg he hp

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
