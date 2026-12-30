import ClassicalFPP.SectionEightPlaneTrace
import ClassicalFPP.SectionEightWallStabilizer
import ClassicalFPP.SectionEightSplitCentralizer
import ClassicalFPP.SectionEightSplitParabolic
import ClassicalFPP.OrdinaryCartanTrace
import AlgebraicFPP.OrdinarySplitGrading

/-! Trace of the adjoint action of a split axis on the whole ordinary parabolic. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
local notation "I" => Index r δ
local notation "L" => C.defining
local notation "A₀" i:arg => C.splitAxis hd i
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
local notation "H" => C.splitElement hd
local notation "q" => C.splitParabolic hd

include T hδ hr in
theorem parabolic_axis_trace (i : Fin r) :
    LinearMap.trace ℂ (q) (ad ℂ (q) ⟨A₀ i,C.splitAxis_mem hd i⟩) =
      4 * (2 * ((r:ℂ) - 1 - i.val) + 1/2 + δ) := by
  obtain ⟨U,_,hu,hg,_⟩ := T.exists_plane_cayley hd hδ
  have hreal := OrdinaryGrading.eigenvalues_real P (H) (C.real_splitElement hd hr)
    (C.splitElement_theta hd)
  have h := parabolic_trace_of_conjugation (H) T.cartan.h (T.element (splitHeight r))
    hreal U hg ⟨A₀ i,C.splitAxis_mem hd i⟩ (fun _ h ↦ C.splitAxis_central hd h i)
    (T.embed (C.splitCoroot hd i)) (hu i)
  exact h.trans (T.plane_trace hd hδ i)

end ClassicalFPP.SectionEight.StarCoordinates
