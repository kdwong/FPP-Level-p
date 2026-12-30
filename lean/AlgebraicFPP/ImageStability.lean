import SharedGK.BottomLayer.LeftBottomLayer
import Mathlib.RepresentationTheory.Subrepresentation

/-! The compact images in a chosen quotient are subrepresentations. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

section

variable {K U V A Y : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup Y] [Module ℂ Y]

/-- The image of the inverse image of a compact subspace remains stable
when the defining maps are compact intertwiners. -/
theorem stable_layer_image (ρ : Representation ℂ K U) (σ : Representation ℂ K V)
    (α : Representation ℂ K A) (η : Representation ℂ K Y)
    (f : U →ₗ[ℂ] A) (k : V →ₗ[ℂ] A) (p : V →ₗ[ℂ] Y)
    (hf : ∀ g u, f (ρ g u) = α g (f u)) (hk : ∀ g v, k (σ g v) = α g (k v))
    (hp : ∀ g v, p (σ g v) = η g (p v)) :
    ∀ g, ∀ y ∈ ((LinearMap.range f).comap k).map p,
      η g y ∈ ((LinearMap.range f).comap k).map p := by
  rintro g _ ⟨v, hv, rfl⟩
  obtain ⟨u, hu⟩ := hv
  refine ⟨σ g v, ⟨ρ g u, ?_⟩, hp g v⟩
  exact (hf g u).trans ((congrArg (α g) hu).trans (hk g v).symm)

end

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "H" => ambient P ha
local notation "J" => levi Q hb
local notation "𝓛" => leftInduction Q ha hb Q.degree
local notation "𝓡" => rightInduction Q ha hb Q.degree


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The left compact layer in the given subquotient, with the restricted
action of the ambient compact group. -/
def leftImageSubrepresentation (W : GK.{0} J) {N Y : GK.{0} H}
    (k : N ⟶ (𝓛).obj W) (p : N ⟶ Y) : Subrepresentation Y.compactAction where
  toSubmodule := leftImageInQuotient C W k p
  apply_mem_toSubmodule g _ hy :=
    stable_layer_image (leftCompactDerived C W).compactAction N.compactAction
      ((𝓛).obj W).compactAction Y.compactAction (GK.linear (leftBottomLayerMap C W))
      (GK.linear k) (GK.linear p) (GK.group (leftBottomLayerMap C W))
      (GK.group k) (GK.group p) g _ hy

/-- The right compact layer in the same category, with its inherited action. -/
def rightImageSubrepresentation (W : GK.{0} J) {N Y : GK.{0} H}
    (k : N ⟶ (𝓡).obj W) (p : N ⟶ Y) : Subrepresentation Y.compactAction where
  toSubmodule := imageInQuotient C W k p
  apply_mem_toSubmodule g _ hy :=
    stable_layer_image (compactDerived C W).compactAction N.compactAction
      ((𝓡).obj W).compactAction Y.compactAction (GK.linear (bottomLayerOnGK C W))
      (GK.linear k) (GK.linear p) (GK.group (bottomLayerOnGK C W))
      (GK.group k) (GK.group p) g _ hy

end ClassicalFPP.ABPTV
