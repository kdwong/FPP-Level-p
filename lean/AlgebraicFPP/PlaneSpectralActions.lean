import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactSigns
import AlgebraicFPP.PlaneJointLieAction
import AlgebraicFPP.PlaneSignSubmodules

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

open Langlands.HarishChandra Langlands.RealCoveringGroups ClassicalFPP.SectionFour.RealPlane

variable {m : ℕ} {K l : Type} [Group K] [LieRing l] [LieAlgebra ℂ l]
  {P : HarishChandraPair K l} (Z : GK.{0} P)
  (j : Fin (m+1) → planeLie →ₗ⁅ℂ⁆ l)
  (e : Basis (PlaneSigns (m+1) × (Fin (m+1) → ℕ)) ℂ Z.V)

/-- For the two limits in the principal series only the inducing character
at the identity is needed. For every other plane the two strings are
separated by their circle weights. The compact components act through
plane determinants with product one. -/
theorem plane_actions_of_weights {d : Fin (m+1) → ℕ}
    (hd : ∀ i, 0 < d i) (hc : ∀ i k, i ≠ k → ∀ Y, ⁅j i planeH,j k Y⁆ = 0)
    (hspan : ∀ X : l, ∃ u : Fin (m+1) → planeLie, ∀ i,
      ⁅j i planeH,X - ∑ k, j k (u k)⁆ = 0)
    (he : ∀ u i, Z.lieAction (j i planeH) (e u) = frequency d u i • e u)
    (hl : ∀ i, d i = 1 → LimitEvaluation Z.lieAction j e i)
    (hn : ∀ k : K, ∃ δ : Signs (m+1), ∀ i, P.adjoint k (j i planeH) = δ.val i • j i planeH) :
    PlaneActions Z e where
  lie := oriented_lie Z.lieAction j hc e hd he hl hspan
  compact k := by
    obtain ⟨δ,hδ⟩ := hn k
    refine ⟨δ,fun s a ↦ ⟨changeOrientation δ s,fun i ↦ rfl,?_⟩⟩
    apply reflected_mem e hd (axes Z.lieAction j) he δ (Z.compactAction k)
    intro i v
    unfold axes
    rw [Z.isGK.2.1 k,hδ,map_smul,LinearMap.smul_apply]

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
