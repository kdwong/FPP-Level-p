import ClassicalFPP.SectionEightTerminalCentral
import ClassicalFPP.ComplexRankOneCorrection

/-! The compact correction at the last wall carries the larger parabolic into the minimal parabolic. -/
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
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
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

theorem rowForm_compact {Y X : 𝔤} {t : ℂ} (ht : t ≠ 0)
    (hy : ⁅V₀,Y⁆ = t • Y) (hx : X ∈ P.k) : C.rowForm Y X = 0 := by
  have he := C.rowForm_invariant Y V₀ X
  rw [show ⁅V₀,X⁆ = 0 from C.scalarElement_central ⟨X,hx⟩,← lie_skew Y V₀,hy,
    map_zero,map_neg,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,
    eq_neg_iff_add_eq_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left ht

theorem terminal_compact_action (hδ : δ ≤ 1) {X : 𝔤} (hx : X ∈ P.k) (hs : ⁅S₀,X⁆ = 0) :
    (R₀).CompactAction X := by
  have hp (u v : Fin n) := C.rowForm_compact (by norm_num : (2:ℂ) ≠ 0)
    (C.plane_signs u v).1 hx
  have hn (u v : Fin n) := C.rowForm_compact (by norm_num : (-2:ℂ) ≠ 0)
    ((C.plane_signs u v).2.trans (neg_smul (2:ℂ) _).symm) hx
  exact ⟨hp a b,hn a b,fun i ↦ hp (firstIndex hd i) (extraIndex hd i),
    fun i ↦ hn (firstIndex hd i) (extraIndex hd i),
    C.terminal_positive hd hδ (C.terminal_compact_rotation hd hx hs (C.terminal_e_mem hd)),
    C.terminal_negative hd hδ (C.terminal_compact_rotation hd hx hs (C.terminal_f_mem hd))⟩

variable {x : Fin n → ℝ} (D₀ : DiagonalChamber C x)

include D₀ in
theorem terminal_correction (hδ : δ ≤ 1) {Y : 𝔤}
    (hy : Y ∈ nonnegativeAdjointSubalgebra S₀) :
    Y - (R₀).correction Y ∈ C.splitParabolic hd := by
  have hm : Y ∈ (C.splitParabolic hd).toSubmodule ⊔ P.k.toSubmodule := by
    rw [D₀.split_spans hd hδ]
    trivial
  obtain ⟨Z,hz,X,hx,he⟩ := Submodule.mem_sup.mp hm
  have hX : X ∈ nonnegativeAdjointSubalgebra S₀ := by
    simpa only [← he,add_sub_cancel_left] using
      (nonnegativeAdjointSubalgebra S₀).sub_mem hy (C.split_le_terminal hd hz)
  have hs := (C.terminal_compact_iff hd hx).mp hX
  exact ComplexRankOne.correct_mem (C.terminal_commutes hd).1 hz
    (C.terminal_compact_action hd hδ hx hs) (C.terminal_central_remainder hd hs) he.symm

end ClassicalFPP.SectionEight.StarCoordinates
