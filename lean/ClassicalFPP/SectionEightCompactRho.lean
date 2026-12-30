import ClassicalFPP.SectionEightWeights
import ClassicalFPP.SectionEightPairSums

/-! The compact half-sum and the doubled shifted coordinates. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))

theorem compact_unit (i j : J) (h : side i = side j) :
    ∃ X : P.k, C.compact X = orthogonalPairingRootVector (opp) opposite_twice i j := by
  let Y := orthogonalPairingRootVector (opp) opposite_twice i j
  let u := C.phi.symm Y
  have hu : C.phi u = Y := C.phi.apply_symm_apply _
  have hc (k : J) : side (opposite k) = !(side k) := by cases k <;> rfl
  have hk : u ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed]
    apply C.phi.injective
    apply Subtype.ext
    change (C.phi (complexificationLieEquiv P.theta u)).val = (C.phi u).val
    rw [C.theta,hu,matrixTheta_eq_self_iff]
    intro k l hkl
    change (Matrix.single i j (1 : ℂ) : Matrix J J ℂ) k l -
      (Matrix.single (opposite j) (opposite i) 1 : Matrix J J ℂ) k l = 0
    have h₁ : ¬ (i = k ∧ j = l) := by rintro ⟨rfl,rfl⟩; exact hkl h
    have h₂ : ¬ (opposite j = k ∧ opposite i = l) := by
      rintro ⟨rfl,rfl⟩
      exact hkl (by rw [hc,hc,h])
    simp [h₁,h₂]
  exact ⟨⟨u,hk⟩,hu⟩

theorem compact_difference {i j : Fin n} (hij : i ≠ j) :
    ∃ α : D.h.root, α.val.toLinear = C.basis i - C.basis j :=
  compactRoot_of_matrix_unit D.h (opp) opposite_twice (color)
    C.compact C.compact_injective C.weights C.compact_diagonal C.compact_unit
    (.inl i) (.inl j) rfl (by simp [opposite]) (sub_ne_zero.mpr (C.basis.injective.ne hij))

theorem compact_positive_image :
    ((Finset.univ.filter (fun α : D.h.root ↦ 0 < (α.val D.positiveElement).re)).image
      (fun α ↦ α.val.toLinear)) = (pairs n).image (difference C.basis) := by
  ext v
  constructor
  · intro hv
    obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,j,hij,he⟩ := C.positive_root α (Finset.mem_filter.mp hα).2
    exact Finset.mem_image.mpr ⟨(i,j),(mem_pairs _).mpr hij,he.symm⟩
  intro hv
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := Finset.mem_image.mp hv
  have hij : i < j := (mem_pairs _).mp hp
  obtain ⟨α,hα⟩ := C.compact_difference hij.ne
  refine Finset.mem_image.mpr ⟨α,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hα⟩
  change 0 < ((α.val : Module.Dual ℂ D.h) D.positiveElement).re
  rw [hα,LinearMap.sub_apply,C.basis_apply,C.basis_apply,Complex.sub_re,sub_pos]
  exact C.order hij

theorem compact_rho : 2 • D.rho = ∑ p ∈ pairs n, difference C.basis p := by
  have he := congrArg (fun s ↦ ∑ v ∈ s, v) C.compact_positive_image
  rw [Finset.sum_image (cartanRoot_toLinear_injective D.h).injOn,
    Finset.sum_image (difference_inj C.basis)] at he
  rw [CompactWeightData.rho,he,two_smul,← add_smul,show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,one_smul]

theorem shifted_weight {m : Fin n → ℤ} (hm : Antitone m) (hp : ∀ i j, m i % 2 = m j % 2) :
    C.weight m + 2 • D.rho = C.weight (Sites.ofWeight m hm hp).val := by
  rw [C.compact_rho]
  apply C.basis.repr.injective
  ext k
  simp only [weight,map_add,Finsupp.add_apply,difference_count,realCoordinateWeightMap_coefficients,
    Sites.ofWeight]
  push_cast
  ring

end StarCoordinates
end ClassicalFPP.SectionEight
