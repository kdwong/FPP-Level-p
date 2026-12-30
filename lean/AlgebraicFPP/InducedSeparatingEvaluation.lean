import AlgebraicFPP.CompactOrbitSeparation
import AlgebraicFPP.Symplectic.StandardEvaluation

/-! Compact separation for the two adjunctions of algebraic induction. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [R : P.Presentation]
  {L : GKCoordinates B g} [S : L.Presentation]
  {H : GKCoordinates B h} [T : H.Presentation]

/-- In the compact realization, translates of the composite of the two
counits determine every vector in the induced representation. -/
theorem separating_induced_evaluation
    (r : GKCoordinates.CompactRestriction P L)
    (j : h →ₗ⁅ℂ⁆ g) (hspan : j.range.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {W : Representations.{0} H} {M : Representations.{0} L} {Z : Representations.{0} P}
    {e : Z.V →ₗ[ℂ] M.V} (hM : IsCoinduced j W M)
    (he : IsZuckerman r.coordinate.toCoalgHom.toLinearMap M Z e) :
    ∃ f : Z.V →ₗ[ℂ] W.V, (∀ x v, f (Z.action (j x) v) = W.action x (f v)) ∧
      ∀ v, (∀ k, f (Z.compactAction k v) = 0) → v = 0 := by
  obtain ⟨b,hb⟩ := hM.separating
  have hf (x v) : b (e (Z.action (j x) v)) = W.action x (b (e v)) :=
    (congrArg b (he.1.1 (j x) v)).trans (hb.1.1 x (e v))
  refine ⟨b.comp e,hf,evaluation_translates_separate (Z := Z) j hspan _ ?_ ?_⟩
  · intro x v hv
    exact (hf x v).trans ((congrArg (W.action x) hv).trans (map_zero _))
  intro Y i hi
  have hY : Y.Intertwines Z (GK.linear i) := morphism_intertwines i
  have h := (restrictCompact_intertwines_iff r Z M e).mpr he.1
  have h₀ : e.comp (GK.linear i) = 0 :=
    hb.2 _ _ (intertwines_comp h (restrictCompact_map r hY)) hi
  exact he.map_ext hY (intertwines_zero Y Z) (h₀.trans (LinearMap.comp_zero e).symm)

end Representations

end ClassicalFPP
