import ClassicalFPP.SectionEightTerminalCorrection
import ClassicalFPP.ComplexRankOneOrbit
import ClassicalFPP.CartanTraceInvariant

/-! The compact action on the terminal rows and its inverse. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)


variable (hd : n = 2*(r+1)+δ)
local notation "j₀" => Fin.last r
local notation "a" => planeFirst hd (j₀)
local notation "b" => planeSecond hd (j₀)
local notation "E" => C.splitPositive hd (j₀)
local notation "F" => C.splitNegative hd (j₀)
local notation "T" => ((C.splitCoroot hd (j₀) : P.k) : 𝔤)
local notation "W" => C.splitAxis hd (j₀)
local notation "I₀" => Fin 2 × Fin δ
local notation "E₁" i:arg => C.positivePlane (firstIndex hd i) (extraIndex hd i)
local notation "F₁" i:arg => C.negativePlane (firstIndex hd i) (extraIndex hd i)
local notation "R₀" => C.terminalRow hd
local notation "H₀" j:arg => ((C.splitCoroot hd j : P.k) : 𝔤)
local notation "A₀" j:arg => C.splitAxis hd j
local notation "S₀" => C.blockElement hd terminalHeight
local notation "S" => C.splitElement hd

theorem terminalSpace_map (U : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤)) (hc : U V₀ = V₀) (hs : U S₀ = S₀)
    {t : ℂ} {X : 𝔤} (hx : X ∈ C.terminalSpace hd t) :
    U X ∈ C.terminalSpace hd t := by
  obtain ⟨hx,hx'⟩ := hx
  constructor
  · rw [← hc,← LieEquiv.map_lie,hx,map_smul]
  intro j hj
  rw [← (C.terminal_stabilizer hd U hc hs j hj).2,← LieEquiv.map_lie,hx' j hj,map_zero]

open RationalComodule
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
  (hfix : atPoint p P.adjoint (C.blockElement hd terminalHeight) =
    C.blockElement hd terminalHeight)
local notation "σ" => atPoint p P.adjoint

include hfix in
theorem terminal_translated {Y : 𝔤} (hy : Y ∈ C.splitParabolic hd) :
    σ Y ∈ nonnegativeAdjointSubalgebra S₀ := by
  let U := atPointLieEquiv p P.adjoint P.preservesBracket
  have hu (Z : 𝔤) : U Z = σ Z := atPointLieEquiv_apply _ _ _ _
  have he := map_mem_nonnegativeAdjoint U S₀ (C.split_le_terminal hd hy)
  rw [hu,hu,hfix] at he
  exact he

include hA hK hfix

theorem terminal_fixed (j : Fin (r+1)) (hj : j ≠ j₀) :
    σ (A₀ j) = A₀ j ∧ σ (H₀ j) = H₀ j := by
  let U := atPointLieEquiv p P.adjoint P.preservesBracket
  have hu (Z : 𝔤) : U Z = σ Z := atPointLieEquiv_apply _ _ _ _
  have hc := P.adjoint_fixed_of_commutes hA hK _ C.scalarElement_central p
  rw [← hu,← hu]
  exact C.terminal_stabilizer hd U ((hu _).trans hc) ((hu _).trans hfix) j hj

theorem terminal_orbit (hδ : δ ≤ 1) : (R₀).Orbit σ := by
  let U := atPointLieEquiv p P.adjoint P.preservesBracket
  have hu (Z : 𝔤) : U Z = σ Z := atPointLieEquiv_apply _ _ _ _
  have hc : U V₀ = V₀ := (hu _).trans (P.adjoint_fixed_of_commutes hA hK _
    C.scalarElement_central p)
  have hs : U S₀ = S₀ := (hu _).trans hfix
  have hc' : U.symm V₀ = V₀ := U.symm_apply_eq.mpr hc.symm
  have hs' : U.symm S₀ = S₀ := U.symm_apply_eq.mpr hs.symm
  refine ⟨?_,atPoint_lie p P.adjoint P.preservesBracket,?_,?_,?_,?_⟩
  · intro X Y
    exact congrArg ((1/2:ℂ) * ·) (P.trace_invariant hA hK L p X Y)
  · rw [← hu]
    exact C.terminal_positive hd hδ (C.terminalSpace_map hd U hc hs (C.terminal_e_mem hd))
  · rw [← hu]
    exact C.terminal_negative hd hδ (C.terminalSpace_map hd U hc hs (C.terminal_f_mem hd))
  · exact ⟨U.symm E,C.terminal_positive hd hδ
      (C.terminalSpace_map hd U.symm hc' hs' (C.terminal_e_mem hd)),
      (hu _).symm.trans (U.apply_symm_apply _)⟩
  exact ⟨U.symm F,C.terminal_negative hd hδ
    (C.terminalSpace_map hd U.symm hc' hs' (C.terminal_f_mem hd)),
    (hu _).symm.trans (U.apply_symm_apply _)⟩

end ClassicalFPP.SectionEight.StarCoordinates
