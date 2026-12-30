import ClassicalFPP.SectionEightTerminalExponent
import ClassicalFPP.SectionEightTerminalOrbit

/-! Invariance of the complementary exponent on the compact stabilizer of the last wall. -/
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
local notation "I" => Fin (r+1)
open ComplexRankOne SectionSix
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

theorem terminal_rotation_central (j : Directions (Fin 2 × Fin δ)) :
    ⁅S₀,(R₀).rotation j⁆ = 0 := by
  have h := (C.terminal_commutes hd).2
  rcases j with _|(i|i)
  · have hm (z : ℂ) (Y : 𝔤) : ⁅S₀,z • Y⁆ = z • ⁅S₀,Y⁆ := map_smul (LieAlgebra.ad ℂ (𝔤) (S₀)) z Y
    rw [rotation,circle,hm,h.coroot,smul_zero]
  · exact h.down i
  exact h.up i

theorem terminal_rotation_mem (j : Directions (Fin 2 × Fin δ)) :
    (R₀).rotation j ∈ P.k := by
  have h (X Y : 𝔤) (hx : X ∈ P.p) (hy : Y ∈ P.p) : ⁅X,Y⁆ ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed,LieEquiv.map_lie,
      (cartan_noncompact_iff_complexTheta_neg (P := P) X).mp hx,
      (cartan_noncompact_iff_complexTheta_neg (P := P) Y).mp hy,neg_lie,lie_neg,neg_neg]
  rcases j with _|(i|i)
  · rw [rotation,circle,C.terminal_coroot]
    exact P.k.smul_mem _ (C.splitCoroot hd j₀).val.property
  · exact h (E₁ i) F (C.positivePlane_mem _ _) (C.negativePlane_mem _ _)
  exact h E (F₁ i) (C.positivePlane_mem _ _) (C.negativePlane_mem _ _)

theorem precedingExponent_compact (x : I → ℝ) (t : ℝ) {Y : 𝔤} (hy : Y ∈ P.k)
    (hs : ⁅S₀,Y⁆ = 0) : C.precedingExponent hd x t Y = C.determinantTrace (t:ℂ) Y := by
  have h₀ : C.axial hd Y = 0 := C.axial_compact hd ⟨Y,hy⟩
  rw [C.terminal_grading,C.splitElement_eq_block] at hs
  rw [C.precedingExponent_apply,C.residualTrace_eq (shortened hd) (t:ℂ)
    regularHeight regularHeight_pos hs,h₀]
  simp

open RationalComodule
variable
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
  (hfix : atPoint p P.adjoint (C.blockElement hd terminalHeight) =
    C.blockElement hd terminalHeight)
local notation "σ" => atPoint p P.adjoint

include hA hK hfix in
theorem precedingExponent_invariant (x : I → ℝ) (t : ℝ) (Y : 𝔤) :
    C.precedingExponent hd x t (σ Y) = C.precedingExponent hd x t Y := by
  have hh := hfix
  rw [C.terminal_grading,C.splitElement_eq_block] at hh
  rw [C.precedingExponent_apply,C.precedingExponent_apply,
    C.residualTrace_invariant (shortened hd) (t:ℂ) regularHeight regularHeight_pos hA hK p hh]
  apply congrArg (· + C.residualTrace (shortened hd) (t:ℂ) Y)
  apply Finset.sum_congr rfl
  intro i _
  rw [C.axial_fixed hd hA hK p Y i.castSucc
    (C.terminal_fixed hd hA hK p hfix i.castSucc i.castSucc_ne_last).1]

end ClassicalFPP.SectionEight.StarCoordinates
