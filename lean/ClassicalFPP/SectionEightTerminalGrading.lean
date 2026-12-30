import ClassicalFPP.SectionEightSplitSpectrum
import ClassicalFPP.SectionEightPlaneStabilizer

/-! The last wall is the regular grading on the preceding planes. -/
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

open SignedSpectrum

variable (hd : n = 2*(r+1)+δ)
local notation "j₀" => Fin.last r
local notation "a" => planeFirst hd (j₀)
local notation "b" => planeSecond hd (j₀)
local notation "E" => C.splitPositive hd (j₀)
local notation "F" => C.splitNegative hd (j₀)
local notation "T" => ((C.splitCoroot hd (j₀) : P.k) : 𝔤)
local notation "W" => C.splitAxis hd (j₀)
local notation "S₀" => C.blockElement hd terminalHeight
local notation "S" => C.splitElement hd

theorem shortened (h : n = 2*(r+1)+δ) : n = 2*r+(2+δ) := by omega

theorem terminal_grading : S₀ = C.splitElement (shortened hd) := by
  rw [blockElement,Fin.sum_univ_castSucc,(terminalHeight_zero j₀).mpr rfl,
    Complex.ofReal_zero,zero_smul,add_zero,splitElement]
  apply Finset.sum_congr rfl
  intro i _
  have he : terminalHeight i.castSucc = (r:ℝ) - i.val := regularHeight_eq i
  rw [he,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast]
  rfl

theorem preceding_plane (j : Fin (r+1)) (hj : j ≠ j₀) : ∃ i : Fin r, j = i.castSucc := by
  have h : j.val ≠ r := fun he ↦ hj (Fin.ext he)
  exact ⟨⟨j.val,by omega⟩,rfl⟩

theorem terminal_preceding {X : 𝔤} (h : ⁅S₀,X⁆ = 0) (j : Fin (r+1)) (hj : j ≠ j₀) :
    ⁅C.splitAxis hd j,X⁆ = 0 := by
  obtain ⟨i,rfl⟩ := preceding_plane j hj
  rw [C.terminal_grading] at h
  exact C.splitAxis_central (shortened hd) h i

theorem terminal_stabilizer (σ : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤)) (hc : σ V₀ = V₀)
    (hs : σ S₀ = S₀) (j : Fin (r+1)) (hj : j ≠ j₀) :
    σ (C.splitAxis hd j) = C.splitAxis hd j ∧
    σ ((C.splitCoroot hd j : P.k) : 𝔤) = ((C.splitCoroot hd j : P.k) : 𝔤) := by
  obtain ⟨i,rfl⟩ := preceding_plane j hj
  rw [C.terminal_grading] at hs
  obtain ⟨he,hf⟩ := C.fixes_split_planes (shortened hd) σ hc hs i
  constructor
  · exact (map_add σ _ _).trans (congrArg₂ (· + ·) he hf)
  rw [← (C.split_triple hd i.castSucc).lie_e_f,LieEquiv.map_lie]
  exact congrArg₂ (fun X Y : 𝔤 ↦ ⁅X,Y⁆) he hf

theorem terminal_order_refines (i j : SignedSpectrum.Index (Fin (r+1)))
    (h : value terminalHeight i < value terminalHeight j) :
    value regularHeight i < value regularHeight j := by
  have hd' (u : Fin (r+1)) : regularHeight u = terminalHeight u + 1 := by
    rw [regularHeight,terminalHeight,show r+1-u.val = r-u.val+1 by omega,Nat.cast_add,Nat.cast_one]
  rcases i with _|(i|i) <;> rcases j with _|(j|j) <;> simp only [value,hd'] at h ⊢ <;> try linarith
  · linarith [terminalHeight_nonneg j]
  · linarith [terminalHeight_nonneg i]
  linarith [terminalHeight_nonneg i,terminalHeight_nonneg j]

theorem split_le_terminal : C.splitParabolic hd ≤ nonnegativeAdjointSubalgebra S₀ := by
  intro Y hy
  apply ((C.block_grading hd terminalHeight).mem_iff C.defining_injective Y).mpr
  exact fun i j h ↦ (C.split_mem_iff hd Y).mp hy i j (terminal_order_refines i j h)

theorem terminal_compact_iff [IsKilling ℂ (ℂ ⊗[ℝ] g)] {X : 𝔤} (hx : X ∈ P.k) :
    X ∈ nonnegativeAdjointSubalgebra S₀ ↔ ⁅S₀,X⁆ = 0 := by
  rw [C.terminal_grading]
  exact C.split_compact_iff (shortened hd) hx

end ClassicalFPP.SectionEight.StarCoordinates
