import SharedGK.Modules.Basic
import ClassicalFPP.CartanOrdinaryReciprocity
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.OrdinarySplitData

/-! Variation of evaluation in an ordinary induced family. -/

noncomputable section
open TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
  {a : Type u} [AddCommGroup a] [Module ℂ a]
  (D : OrdinaryInduction.SplitData N a) (Z : Representations.{u} M)
  {U : Type u} [AddCommGroup U] [Module ℂ U]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀

variable (ν d : Module.Dual ℂ a) (v : ℂ)
local notation "S" => (N.parameterFunctor (D.character ν) P.preservesBracket).obj Z
local notation "Sv" => (N.parameterFunctor (D.character (ν + v • d)) P.preservesBracket).obj Z
local notation "ev" => N.parameterEvaluation P.preservesBracket (D.character ν) Z
local notation "evv" => N.parameterEvaluation P.preservesBracket (D.character (ν + v • d)) Z

/-- A linear functional on the Lie algebra which annihilates the compact
algebra and coincides with the change of parameter on the parabolic
computes the change of action after evaluation on the inducing space. -/
theorem ordinary_moving_fibre
    (ζ : Module.Dual ℂ g)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hp : ∀ Y : N.parabolicData.parabolic, d (D.projection Y) = ζ Y.val)
    (hk : ∀ Y : P.k, ζ Y.val = 0)
    [TauCeti.Comodule ℂ (A) U]
    (f : letI := (S).coaction; Hom ℂ (A) U (S).V)
    (fv : letI := (Sv).coaction; Hom ℂ (A) U (Sv).V)
    (he : ∀ u : U, (ev) (f u) = (evv) (fv u)) (X : g) (u : U) :
    (evv) ((Sv).action X (fv u)) - (ev) ((S).action X (f u)) =
      (v * ζ X) • (ev) (f u) := by
  refine N.parameterEvaluation_action_sub_of_matched_compact_maps P.preservesBracket Z
    (χ₁ := D.character ν) (χ₂ := D.character (ν + v • d)) f fv he (v • ζ) ?_ ?_ ?_ X u
  · intro Y
    rw [D.differential, D.differential, LinearMap.add_apply, add_sub_cancel_left,
      LinearMap.smul_apply, hp, LinearMap.smul_apply]
  · intro Y
    have hY : P.inclusion Y ∈ P.k := by
      rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
      exact ⟨Y, rfl⟩
    change v * ζ (P.inclusion Y) = 0
    rw [hk ⟨_, hY⟩, mul_zero]
  · change N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact hspan

end ClassicalFPP.CartanPair
