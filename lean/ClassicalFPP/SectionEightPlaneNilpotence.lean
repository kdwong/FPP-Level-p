import ClassicalFPP.SectionEightDiagonalRoots
import ClassicalFPP.SectionEightEndTriple
import Mathlib.Algebra.Lie.Weights.Chain

/-! Nilpotence of the two plane root vectors in the adjoint representation. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "R" => orthogonalPairingRootVector (opposite (n := n)) opposite_twice

theorem unit_weight (i j : J) (Y : T.cartan.h) :
    ⁅Y.val,C.phi.symm (R i j)⁆ =
      (T.weights i Y - T.weights j Y) • C.phi.symm (R i j) := by
  obtain ⟨Z,rfl⟩ := T.embed.surjective Y
  have ht : C.phi ((Z : P.k) : 𝔤) = orthogonalPairingDiagonal (opposite (n := n))
      opposite_twice (diagonalEntries (C.coords Z)) (entries_opposite _) := Subtype.ext (C.diag Z)
  have he (k : J) : T.weights k (T.embed Z) = diagonalEntries (C.coords Z) k := by
    change C.weights k (T.embed.symm (T.embed Z)) = _
    rw [T.embed.symm_apply_apply,C.weights_apply]
  change ⁅(T.embed Z).val,C.phi.symm (R i j)⁆ =
    (T.weights i (T.embed Z) - T.weights j (T.embed Z)) • C.phi.symm (R i j)
  rw [he,he]
  apply C.phi.injective
  change C.phi ⁅((Z : P.k) : 𝔤),C.phi.symm (R i j)⁆ =
    C.phi ((diagonalEntries (C.coords Z) i - diagonalEntries (C.coords Z) j) • C.phi.symm (R i j))
  rw [LieEquiv.map_lie,map_smul,ht,C.phi.apply_symm_apply,lie_orthogonalPairingDiagonal_rootVector]

theorem unit_nilpotent (i j : J) (hij : T.weights i ≠ T.weights j) :
    IsNilpotent (ad ℂ (𝔤) (C.phi.symm (R i j))) := by
  let α : T.cartan.h → ℂ := fun Y ↦ T.weights i Y - T.weights j Y
  have hn : α ≠ 0 := by
    intro hz
    exact hij (LinearMap.ext fun Y ↦ sub_eq_zero.mp (congrFun hz Y))
  have hm : C.phi.symm (R i j) ∈ weightSpace (𝔤) α := by
    rw [mem_weightSpace]
    exact T.unit_weight i j
  exact isNilpotent_ad_of_mem_rootSpace T.cartan.h hn (weightSpace_le_genWeightSpace (𝔤) α hm)

include T in
theorem plane_nilpotent (i j : Fin n) :
    IsNilpotent (ad ℂ (𝔤) (C.positivePlane i j)) ∧
      IsNilpotent (ad ℂ (𝔤) (C.negativePlane i j)) := by
  have hn : T.weights (.inl i) ≠ T.weights (.inr j) := by
    intro he
    have h₀ := LinearMap.congr_fun he (T.element (fun _ ↦ 1))
    rw [T.weights_element,T.weights_element] at h₀
    norm_num [entry] at h₀
  exact ⟨T.unit_nilpotent _ _ hn,T.unit_nilpotent _ _ hn.symm⟩

end ClassicalFPP.SectionEight.DiagonalChamber
