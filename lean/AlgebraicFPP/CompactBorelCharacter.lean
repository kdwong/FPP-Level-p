import AlgebraicFPP.RegularParabolic
import ClassicalFPP.BottomLayerGradingScalar

/-! The infinitesimal character of an inducing module for a regular grading
is read off on the Cartan from any occurring compact highest weight. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace BottomLayerCartan


variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta


variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}

variable {D : CompactWeightData P} (T : BottomLayerCartan D Q)

theorem shift_eq_zero_of_compact (hall : P.k = ⊤) : T.noncompactShift = 0 := by
  letI := Q.noncompactRadical_subsingleton hall
  unfold noncompactShift
  ext H : 1
  simp only [LinearMap.comp_apply]
  exact (congrArg (LinearMap.trace ℂ Q.noncompactRadicalSubspace)
    (Subsingleton.elim _ 0)).trans (map_zero _)

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

theorem regular_parameter (hr : ∀ a : Q.C.h.root, (a.val Q.grading).re ≠ 0)
    (Z : Representations.{0} Q.leviPair) (η₀ : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z η₀)
    (τ : LeviCompactType B) (ξ : T.Weight)
    (hξ : T.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction) :
    η₀.comp T.includeCompact = ξ := by
  obtain ⟨x,hx,hv⟩ := T.exists_leviWeightVector_of_occurs Z τ ξ hξ hocc
  ext H : 1
  let c : Q.leviCenter := ⟨LieSubalgebra.inclusion Q.cartan_le_levi (T.includeCompact H),
    by rw [Q.leviCenter_of_regular hr]; trivial⟩
  have hs := (Q.hasLeviInfinitesimalCharacter_restrictions Z η₀ hχ).2 c x
  exact (smul_left_injective ℂ hx) (hs.symm.trans (hv H))

end BottomLayerCartan
end ClassicalFPP
