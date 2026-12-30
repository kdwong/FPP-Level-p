import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.RationalTangent

/-! The action of the compact Lie algebra on any copy of a rational
compact representation. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair
open RationalComodule TauCeti.Comodule

universe u v
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (M : Representations.{u} P.pairCoordinates)
  {V : Type v} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)

/-- A rational compact intertwiner into a Harish-Chandra pair module
commutes with the action of the complexified compact Lie algebra. -/
theorem action_compact_intertwiner (Y : P.k) :
    letI := c
    letI := M.coaction
    ∀ (j : Hom ℂ (ℂ ⊗[ℝ] A) V M.V) (u : V),
       M.action Y.val (j u) = j (P.compactRationalAction c Y u) := by
  letI := c
  letI := M.coaction
  intro j u
  rw [← P.compactTangentEquiv_inclusion Y]
  exact (congrArg (fun a : Module.End ℂ M.V ↦ a (j u))
    (M.differential (P.compactTangentEquiv Y))).trans
      (differential_natural (P.compactTangentEquiv Y) j u)

end ClassicalFPP.CartanPair
