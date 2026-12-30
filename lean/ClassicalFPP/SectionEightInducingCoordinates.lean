import ClassicalFPP.SectionEightInducingTrace

/-! Compatibility of the normalized exponent with compact conjugation and parameter variation. -/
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

variable {Q : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} (hp : Q = C.splitParabolic hd)

def differentialOn : Q →ₗ⁅ℂ⁆ ℂ := by
  subst Q
  exact C.inducingDifferential hd T hδ t x

theorem differentialOn_apply (Y : Q) :
    C.differentialOn hd T hδ t x hp Y =
      tracePair L (C.inducingElement hd t x) Y.val := by
  subst Q
  rfl

theorem differentialOn_compact (Y : Q) (hy : Y.val ∈ P.k) :
    C.differentialOn hd T hδ t x hp Y = C.determinantTrace t Y.val := by
  subst Q
  exact C.inducing_compact hd T hδ t x Y hy

theorem differentialOn_add (Y : Q) :
    C.differentialOn hd T hδ t 0 hp Y +
      C.splitDifferential hd (fun j ↦ (x j:ℂ)) hp Y =
      splitExponent δ x (C.axial hd Y.val) + C.residualTrace hd t Y.val := by
  rw [C.differentialOn_apply,C.inducing_trace,C.splitDifferential_apply,
    C.direction_axial,add_right_comm]
  congr 1
  rw [splitExponent,splitExponent,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.zero_apply,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_zero]
  ring

variable (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
  (hf : atPoint p P.adjoint (C.splitElement hd) = C.splitElement hd)

include hA hK hf in
theorem inducing_invariant (Y : 𝔤) :
    tracePair L (C.inducingElement hd t x) (atPoint p P.adjoint Y) =
      tracePair L (C.inducingElement hd t x) Y := by
  have hr := C.residualTrace_invariant hd t regularHeight regularHeight_pos
    hA hK p (by rw [← C.splitElement_eq_block]; exact hf) Y
  rw [inducingElement,map_add (tracePair L),LinearMap.add_apply,LinearMap.add_apply,
    C.direction_invariant hd _ hA hK p hf,map_smul (tracePair L),
    LinearMap.smul_apply,LinearMap.smul_apply]
  exact congrArg (fun z ↦ tracePair L (direction (C.axialDirection hd)
    (shiftedExponent δ x)) Y + z) hr

end ClassicalFPP.SectionEight.StarCoordinates
