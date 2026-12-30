import ClassicalFPP.SectionEightTerminalSeparation
import ClassicalFPP.SectionEightTerminalSpectators
import ClassicalFPP.DualRowExpansion

/-! The entire terminal row is the joint eigenspace for the preceding coroots and the compact centre. -/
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

/-- The weight space of the compact centre on which all earlier coroots vanish. -/
def terminalSpace (t : ℂ) : Submodule ℂ (𝔤) where
  carrier := {X | ⁅V₀,X⁆ = t • X ∧ ∀ j : Fin (r+1), j ≠ j₀ → ⁅H₀ j,X⁆ = 0}
  zero_mem' := by
    have hz (Y : 𝔤) : ⁅Y,(0:𝔤)⁆ = 0 := map_zero (LieAlgebra.ad ℂ (𝔤) Y)
    exact ⟨(hz _).trans (smul_zero t).symm,fun _ _ ↦ hz _⟩
  add_mem' := by
    rintro X Y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by rw [LieRing.lie_add,hx,hy,smul_add],
      fun j hj ↦ by rw [LieRing.lie_add,hx' j hj,hy' j hj,add_zero]⟩
  smul_mem' := by
    rintro z X ⟨hx,hx'⟩
    have hl (Y : 𝔤) : ⁅Y,z • X⁆ = z • ⁅Y,X⁆ := map_smul (LieAlgebra.ad ℂ (𝔤) Y) z X
    exact ⟨by rw [hl,hx,smul_comm z t],fun j hj ↦ by rw [hl,hx' j hj,smul_zero]⟩

theorem terminal_orthogonal (i : I₀) :
    C.rowForm E (F₁ i) = 0 ∧ C.rowForm (E₁ i) F = 0 := by
  obtain ⟨-,h₁,h₂⟩ := terminal_indices hd i
  simp [splitPositive,splitNegative,C.rowForm_dual,h₁,h₂,h₁.symm,h₂.symm]

theorem terminal_e_mem : E ∈ C.terminalSpace hd 2 :=
  ⟨(C.plane_signs a b).1,fun j hj ↦ (C.spectator_commutes hd j hj).1.e⟩

theorem terminal_f_mem : F ∈ C.terminalSpace hd (-2) :=
  ⟨(C.plane_signs a b).2.trans (neg_smul (2:ℂ) F).symm,
    fun j hj ↦ (C.spectator_commutes hd j hj).1.f⟩

theorem terminal_positive (hδ : δ ≤ 1) {X : 𝔤} (h : X ∈ C.terminalSpace hd 2) :
    (R₀).InPositive X := by
  refine dual_row_expansion (C.terminalSpace hd 2) E (fun i ↦ E₁ i) (C.rowForm F)
    (fun i ↦ C.rowForm (F₁ i)) (C.terminal_e_mem hd) ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun i ↦ ⟨(C.plane_signs _ _).1,fun j hj ↦ (C.spectator_commutes hd j hj).1.ep i⟩
  · rw [C.rowForm_symm]
    exact (R₀).pair
  · exact fun i ↦ (C.rowForm_symm _ _).trans (C.terminal_orthogonal hd i).2
  · exact fun i ↦ (C.rowForm_symm _ _).trans (C.terminal_orthogonal hd i).1
  · intro i j
    rw [C.rowForm_symm,C.terminal_pair]
    by_cases hij : i = j
    · rw [if_pos hij.symm,if_pos hij]
    rw [if_neg (Ne.symm hij),if_neg hij]
  exact fun _ hx ↦ C.terminal_positive_zero hd hδ hx.1 hx.2

theorem terminal_negative (hδ : δ ≤ 1) {X : 𝔤} (h : X ∈ C.terminalSpace hd (-2)) :
    (R₀).InNegative X := by
  refine dual_row_expansion (C.terminalSpace hd (-2)) F (fun i ↦ F₁ i) (C.rowForm E)
    (fun i ↦ C.rowForm (E₁ i)) (C.terminal_f_mem hd) ?_ (R₀).pair
    (fun i ↦ (C.terminal_orthogonal hd i).1) (fun i ↦ (C.terminal_orthogonal hd i).2)
    (R₀).dual ?_ h
  · exact fun i ↦ ⟨(C.plane_signs _ _).2.trans (neg_smul (2:ℂ) (F₁ i)).symm,
      fun j hj ↦ (C.spectator_commutes hd j hj).1.fp i⟩
  exact fun _ hx ↦ C.terminal_negative_zero hd hδ hx.1 hx.2

end ClassicalFPP.SectionEight.StarCoordinates
