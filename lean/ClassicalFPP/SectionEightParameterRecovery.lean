import ClassicalFPP.SectionEightParameterSubspace
import ClassicalFPP.CentralAffineReal

/-! Recovery of the real exponents from the central character relations. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
open StarCoordinates
variable (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1) (t : ℂ)
local notation "I" => Fin (r+1)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "d" k:arg => unpairedSlot hd k
local notation "μ₀" y:arg => T.ordinaryParameter hd t y
local notation "π₀" => T.ordinaryCartan

include hδ in
theorem parameter_recovery (ν : (π₀).rootSystem.rootSpan ℝ)
    (hν : ν.val - μ₀ 0 ∈ T.parameterDirections hd) :
    ∃ y : I → ℝ, ν.val = μ₀ y := by
  obtain ⟨he,hu⟩ := hν
  let y (j : I) := (T.basis.repr ν.val (a j)).re + 1/2
  have hy (j : I) : (y j:ℂ) = T.basis.repr ν.val (a j) + 1/2 := by
    have hr : ((T.basis.repr ν.val (a j)).re:ℂ) = T.basis.repr ν.val (a j) :=
      Complex.ext rfl (T.real_parameter_coordinate ν (a j)).symm
    unfold y
    rw [Complex.ofReal_add,hr,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  refine ⟨y,T.basis.repr.injective ?_⟩
  apply Finsupp.ext
  intro i
  obtain ⟨j,rfl⟩ := (residualOrdering hd).surjective i
  rcases j with j|j|k
  · have h := he j
    rw [map_sub,Finsupp.sub_apply,Finsupp.sub_apply,T.parameter_first,T.parameter_second] at h
    rw [residualOrdering_second,T.parameter_second,hy]
    linear_combination -h
  · rw [residualOrdering_first,T.parameter_first,hy,add_sub_cancel_right]
  have h := hu k
  rw [map_sub,Finsupp.sub_apply,T.parameter_unpaired hd hδ] at h
  rw [residualOrdering_unpaired,T.parameter_unpaired hd hδ]
  exact sub_eq_zero.mp h

include hδ in
theorem ordinary_parameter_of_central_relations (ν : (π₀).rootSystem.rootSpan ℝ)
    (hν : ∀ u : (π₀).Center, (∀ y, (π₀).centralCharacter (μ₀ y) u = 0) →
      (π₀).centralCharacter ν u = 0) :
    ∃ y : I → ℝ, (π₀).centralCharacter ν = (π₀).centralCharacter (μ₀ y) := by
  obtain ⟨ψ,hψ,hχ⟩ := (π₀).central_affine_real (T.ordinaryParameter hd t) (μ₀ 0)
    (T.parameterDirections hd) (T.parameter_difference hd hδ t) ν hν
  obtain ⟨y,hy⟩ := T.parameter_recovery hd hδ t ψ hψ
  exact ⟨y,hχ.trans (congrArg (π₀).centralCharacter hy)⟩

end ClassicalFPP.SectionEight.DiagonalChamber
