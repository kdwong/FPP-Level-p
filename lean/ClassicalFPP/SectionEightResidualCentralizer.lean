import ClassicalFPP.SectionEightResidualElement

/-! Centrality of the residual diagonal on the ordinary Levi. -/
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
open RationalComodule SectionSix
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)
local notation "T" j:arg => ((C.splitCoroot hd j : P.k) : 𝔤)
local notation "E" j:arg => C.splitPositive hd j
local notation "F" j:arg => C.splitNegative hd j
local notation "A₀" j:arg => C.splitAxis hd j

include hd in
private theorem zero_height_unique (hδ : δ ≤ 1) (i j : Fin n)
    (h : (splitHeight r i : ℂ) = -(splitHeight r j : ℂ)) : i = j := by
  have hh : splitHeight r i = -splitHeight r j := by exact_mod_cast h
  have hi := splitHeight_nonneg hd hδ i
  have hj := splitHeight_nonneg hd hδ j
  have ei : r = i.val / 2 := by
    have ht : splitHeight r i = 0 := by linarith
    unfold splitHeight at ht
    exact_mod_cast (sub_eq_zero.mp ht)
  have ej : r = j.val / 2 := by
    have ht : splitHeight r j = 0 := by linarith
    unfold splitHeight at ht
    exact_mod_cast (sub_eq_zero.mp ht)
  exact Fin.ext (by omega)

local notation "H₀" => ((C.diagonalElement (splitHeight r) : P.k) : 𝔤)

include hd in
/-- At most one diagonal coordinate has height zero. Thus the two
off-diagonal blocks of a matrix commuting with the diagonalized
grading vanish by skew-adjointness. -/
theorem diagonal_split_compact (hδ : δ ≤ 1) {X : 𝔤} (hx : ⁅H₀,X⁆ = 0) : X ∈ P.k := by
  apply (cartan_compact_iff_complexTheta_fixed P X).mpr
  apply C.phi.injective
  apply Subtype.ext
  change (C.phi (complexificationLieEquiv P.theta X)).val = (C.phi X).val
  rw [C.theta,matrixTheta_eq_self_iff]
  intro i j hne
  have he := congrArg C.phi hx
  rw [LieEquiv.map_lie,map_zero] at he
  have hb : ⁅(C.phi (H₀)).val,(C.phi X).val⁆ i j = 0 :=
    congrArg (fun Z ↦ Z.val i j) he
  rw [C.diag,diagonalElement,C.coords.apply_symm_apply] at hb
  simp only [Ring.lie_def,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at hb
  have hs := (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mp (C.phi X).property i j
  rcases i with i|i <;> rcases j with j|j
  · exact (hne rfl).elim
  · by_cases ht : i = j
    · subst j
      change (C.phi X).val (.inl i) (.inr i) = -(C.phi X).val (.inl i) (.inr i) at hs
      linear_combination hs / 2
    change (splitHeight r i : ℂ) * _ - _ * -(splitHeight r j : ℂ) = 0 at hb
    have hn : (splitHeight r i : ℂ) - -(splitHeight r j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun e ↦ ht (zero_height_unique hd hδ i j e)
    rw [mul_comm _ (-(splitHeight r j : ℂ)),← sub_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left hn
  · by_cases ht : i = j
    · subst j
      change (C.phi X).val (.inr i) (.inl i) = -(C.phi X).val (.inr i) (.inl i) at hs
      linear_combination hs / 2
    change -(splitHeight r i : ℂ) * _ - _ * (splitHeight r j : ℂ) = 0 at hb
    have hn : -(splitHeight r i : ℂ) - (splitHeight r j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun e ↦ ht (zero_height_unique hd hδ j i e.symm).symm
    rw [mul_comm _ (splitHeight r j : ℂ),← sub_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left hn
  exact (hne rfl).elim

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] {x : Fin n → ℝ}

include hd in
/-- Conjugation fixes the residual diagonal and carries the Levi
into the compact algebra. Each two-plane coroot commutes with the
conjugate Levi, as does the compact scalar. -/
theorem residual_central (T₀ : DiagonalChamber C x) (hδ : δ ≤ 1)
    (X : 𝔤) (hx : ⁅C.splitElement hd,X⁆ = 0) : ⁅C.residualElement hd,X⁆ = 0 := by
  obtain ⟨U,_,hu,hg,hv⟩ := T₀.exists_plane_cayley hd hδ
  have hc : U X ∈ P.k := by
    apply C.diagonal_split_compact hd hδ
    change ⁅(T₀.element (splitHeight r)).val,U X⁆ = 0
    rw [← hg,← LieEquiv.map_lie,hx,map_zero]
  have ht (j : Fin r) : ⁅T j,U X⁆ = 0 := by
    rw [← hu,← LieEquiv.map_lie,C.splitAxis_central hd hx,map_zero]
  apply U.injective
  change U ⁅C.residualElement hd,X⁆ = U 0
  rw [LieEquiv.map_lie,map_zero,hv _ (C.residual_commutes hd),residualElement,sub_lie,
    C.scalarElement_central ⟨_,hc⟩,sum_lie,Finset.sum_eq_zero (fun j _ ↦ ht j),sub_zero]

end ClassicalFPP.SectionEight.StarCoordinates
