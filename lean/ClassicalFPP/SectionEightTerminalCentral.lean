import ClassicalFPP.SectionEightTerminalGrading
import ClassicalFPP.SectionEightTerminalExpansion

/-! The compact centralizer of the last wall centralizes the preceding triples. -/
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

theorem coroot_of_axis (i : Fin (r+1)) :
    ⁅⁅V₀,A₀ i⁆,A₀ i⁆ = (4:ℂ) • H₀ i := by
  have h := C.plane_signs (planeFirst hd i) (planeSecond hd i)
  change ⁅V₀,C.splitPositive hd i⁆ = (2:ℂ) • C.splitPositive hd i ∧
    ⁅V₀,C.splitNegative hd i⁆ = -((2:ℂ) • C.splitNegative hd i) at h
  have hv : ⁅V₀,A₀ i⁆ = (2:ℂ) • C.splitPositive hd i + -((2:ℂ) • C.splitNegative hd i) := by
    rw [splitAxis,LieRing.lie_add,h.1,h.2]
  have hp : ⁅C.splitPositive hd i,A₀ i⁆ = H₀ i := by
    rw [splitAxis,LieRing.lie_add,lie_self,zero_add,(C.split_triple hd i).lie_e_f]
  have hn : ⁅C.splitNegative hd i,A₀ i⁆ = -(H₀ i) := by
    rw [splitAxis,LieRing.lie_add,lie_self,add_zero,← lie_skew,(C.split_triple hd i).lie_e_f]
  have hs (Y : 𝔤) : ⁅(2:ℂ) • Y,A₀ i⁆ = (2:ℂ) • ⁅Y,A₀ i⁆ := smul_lie (2:ℂ) Y _
  rw [hv,add_lie,neg_lie,hs,hs,hp,hn]
  module

theorem terminal_coroot_central {X : 𝔤} (hx : X ∈ P.k) (hs : ⁅S₀,X⁆ = 0)
    (j : Fin (r+1)) (hj : j ≠ j₀) : ⁅H₀ j,X⁆ = 0 := by
  have hX : ⁅X,V₀⁆ = 0 := by rw [← lie_skew,show ⁅V₀,X⁆ = 0 from C.scalarElement_central ⟨X,hx⟩,neg_zero]
  have hA : ⁅X,A₀ j⁆ = 0 := by rw [← lie_skew,C.terminal_preceding hd hs j hj,neg_zero]
  have he : (4:ℂ) • ⁅X,H₀ j⁆ = 0 := by
    have hz (Y : 𝔤) : ⁅Y,(0:𝔤)⁆ = 0 := map_zero (LieAlgebra.ad ℂ (𝔤) Y)
    have ht : ⁅X,(4:ℂ) • H₀ j⁆ = (4:ℂ) • ⁅X,H₀ j⁆ :=
      map_smul (LieAlgebra.ad ℂ (𝔤) X) (4:ℂ) (H₀ j)
    have hh : ⁅X,⁅V₀,A₀ j⁆⁆ = 0 := by rw [leibniz_lie,hX,hA,zero_lie,hz,add_zero]
    rw [← ht,← C.coroot_of_axis,leibniz_lie,hh,hA,zero_lie,hz,add_zero]
  rw [← lie_skew,(smul_eq_zero.mp he).resolve_left (by norm_num),neg_zero]

theorem terminal_central_remainder {X : 𝔤} (hs : ⁅S₀,X⁆ = 0) :
    ⁅C.splitElement hd - (R₀).axis,X⁆ = 0 := by
  rw [sub_lie,C.terminal_axis,splitElement,C.terminal_sum_action hd
    (fun j hj ↦ C.terminal_preceding hd hs j hj)]
  simp

theorem terminal_compact_rotation {X Y : 𝔤} (hx : X ∈ P.k) (hs : ⁅S₀,X⁆ = 0)
    {t : ℂ} (hy : Y ∈ C.terminalSpace hd t) : ⁅X,Y⁆ ∈ C.terminalSpace hd t := by
  obtain ⟨hy,hy'⟩ := hy
  constructor
  · rw [leibniz_lie,show ⁅V₀,X⁆ = 0 from C.scalarElement_central ⟨X,hx⟩,zero_lie,zero_add,hy]
    exact map_smul (LieAlgebra.ad ℂ (𝔤) X) t Y
  intro j hj
  rw [leibniz_lie,C.terminal_coroot_central hd hx hs j hj,hy' j hj,
    zero_lie,zero_add]
  exact map_zero (LieAlgebra.ad ℂ (𝔤) X)

end ClassicalFPP.SectionEight.StarCoordinates
