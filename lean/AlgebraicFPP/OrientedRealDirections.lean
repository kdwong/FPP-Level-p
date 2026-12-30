import SharedGK.Modules.Basic
import AlgebraicFPP.SplitKillingWeight
import ClassicalFPP.SectionSixSplitAxes

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

namespace IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  (E : R.SplitCoordinates a)
local notation "B₀" => P.cartanHermitianForm

namespace SplitAxes

variable {N S E} (D : SplitAxes N S E)

/-- Restricting a real line coordinate to the Cartan gives a real
multiple of the Killing dual of the corresponding split axis. -/
theorem coordinate_mem_rootSpan (T : PositiveCartan (𝔤))
    (hh : T.h ≤ N.parabolicData.parabolic)
    (i : Fin R.f) (hi : D.vector i ≠ 0) (ht : D.vector i ∈ T.h) :
    ((LinearMap.proj (.inl i)).comp E.toLinearMap).comp
      (S.projection.comp (LieSubalgebra.inclusion hh).toLinearMap) ∈ T.rootSystem.rootSpan ℝ := by
  have hr : ((D.lengthSq i).re : ℂ) = D.lengthSq i := by
    apply Complex.conj_eq_iff_re.mp
    exact P.cartanHermitianForm_symm.eq (D.vector i) (D.vector i)
  have h := PositiveCartan.split_killing_weight P T (D.axis i) (D.noncompact i) ht
  have hw : ((LinearMap.proj (.inl i)).comp E.toLinearMap).comp
      (S.projection.comp (LieSubalgebra.inclusion hh).toLinearMap) =
      ((D.lengthSq i).re)⁻¹ • (killingForm ℂ (𝔤) (D.vector i)).comp T.h.incl.toLinearMap := by
    apply LinearMap.ext
    intro X
    change E (S.projection (LieSubalgebra.inclusion hh X)) (.inl i) =
      (((D.lengthSq i).re)⁻¹ : ℝ) • killingForm ℂ (𝔤) (D.vector i) X.val
    rw [Complex.real_smul,Complex.ofReal_inv,hr,LieModule.traceForm_comm ℂ (𝔤) (𝔤),
      ← D.pairing]
    rw [show P.cartanHermitianForm (D.vector i) X.val = _ from
      D.parabolic_axis i (LieSubalgebra.inclusion hh X)]
    exact (inv_mul_cancel_left₀ (D.lengthSq_ne_zero i hi) _).symm
  rw [hw]
  exact Submodule.smul_mem _ _ h

/-- Every simultaneous motion of real lines is a real direction,
including at intersections of root hyperplanes. -/
theorem direction_mem_rootSpan (T : PositiveCartan (𝔤))
    (hh : T.h ≤ N.parabolicData.parabolic)
    (hD : ∀ i, D.vector i ≠ 0) (ht : ∀ i, D.vector i ∈ T.h) (J : Finset (Fin R.f)) :
    (R.lineDirection E J).comp (S.projection.comp (LieSubalgebra.inclusion hh).toLinearMap)
      ∈ T.rootSystem.rootSpan ℝ := by
  have he : (R.lineDirection E J).comp
      (S.projection.comp (LieSubalgebra.inclusion hh).toLinearMap) =
      ∑ i ∈ J, ((LinearMap.proj (.inl i)).comp E.toLinearMap).comp
        (S.projection.comp (LieSubalgebra.inclusion hh).toLinearMap) := by
    ext x
    simp only [lineDirection,LinearMap.comp_apply,LinearMap.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ D.coordinate_mem_rootSpan T hh i (hD i) (ht i)

end SplitAxes
end IntegralDatum
end ClassicalFPP.SectionSix
