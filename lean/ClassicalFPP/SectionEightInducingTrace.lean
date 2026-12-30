import ClassicalFPP.SectionEightSplitCharacter
import ClassicalFPP.SectionEightSplitSpectrum
import ClassicalFPP.SectionEightAxialTrace
import ClassicalFPP.SectionEightResidualCentralizer
import ClassicalFPP.SectionEightResidualTrace
import ClassicalFPP.SectionEightExchangeExponent

/-! The normalized exponent on the entire ordinary parabolic subalgebra. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining


/-- The half-sum of the positive restricted roots, in reduced norm
coordinates, added to the inducing parameter. -/
def shiftedExponent (δ : ℕ) (x : I → ℝ) (j : I) : ℂ :=
  (x j : ℂ) + 2 * ((r:ℂ) - j.val) + 1/2 + δ

/-- Trace representative of the normalized inducing exponent. -/
def inducingElement : 𝔤 :=
  direction (C.axialDirection hd) (shiftedExponent δ x) +
    (t / 2) • C.residualElement hd

include T hδ in
theorem inducing_central (Y : 𝔤) (hy : ⁅H,Y⁆ = 0) :
    ⁅C.inducingElement hd t x,Y⁆ = 0 := by
  rw [inducingElement,add_lie,C.direction_central hd _ _ hy,
    smul_lie (t/2) (C.residualElement hd) Y,
    C.residual_central hd T hδ _ hy,smul_zero,add_zero]

/-- The character is defined on the parabolic before restriction to
the split Levi. -/
def inducingDifferential (T : DiagonalChamber C z) (hδ : δ ≤ 1)
    (t : ℂ) (x : I → ℝ) : (q) →ₗ⁅ℂ⁆ ℂ :=
  parabolicTraceCharacter L H (C.inducingElement hd t x) (C.inducing_central hd T hδ t x)

theorem inducing_trace (Y : 𝔤) :
    tracePair L (C.inducingElement hd t x) Y =
      splitExponent δ x (C.axial hd Y) + C.residualTrace hd t Y := by
  rw [inducingElement,map_add (tracePair L),LinearMap.add_apply,C.direction_axial,
    map_smul (tracePair L),LinearMap.smul_apply,residualTrace,LinearMap.smul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [shiftedExponent,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_one]
  ring

theorem inducing_apply (Y : q) :
    C.inducingDifferential hd T hδ t x Y =
      splitExponent δ x (C.axial hd Y.val) + C.residualTrace hd t Y.val :=
  C.inducing_trace hd t x Y.val

theorem inducing_compact (Y : q) (hy : Y.val ∈ P.k) :
    C.inducingDifferential hd T hδ t x Y = C.determinantTrace t Y.val := by
  have hh : ⁅H,Y.val⁆ = 0 := (C.split_compact_iff hd hy).mp Y.property
  rw [C.splitElement_eq_block hd] at hh
  rw [C.inducing_apply,C.residualTrace_eq hd t regularHeight regularHeight_pos hh]
  have hz : C.axial hd Y.val = 0 := C.axial_compact hd ⟨_,hy⟩
  simp [hz,splitExponent]

end ClassicalFPP.SectionEight.StarCoordinates
