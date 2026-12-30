import ClassicalFPP.SectionEightOrdinarySpectrum

/-! The affine equations for the ordinary inducing parameters. -/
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

theorem real_parameter_coordinate (ν : (π₀).rootSystem.rootSpan ℝ) (i : Fin n) :
    (T.basis.repr ν.val i).im = 0 := by
  let f : Module.Dual ℝ (Module.Dual ℂ T.cartan.h) :=
    Complex.imLm.comp ((Module.Dual.eval ℂ T.cartan.h (T.coordinateElement i)).restrictScalars ℝ)
  have hi : T.coordinateElement i = T.element (Pi.single i 1) := by
    unfold coordinateElement element StarCoordinates.diagonalElement
    apply congrArg T.embed
    apply congrArg C.coords.symm
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply,h]
  have hk : (π₀).rootSystem.rootSpan ℝ ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨α,rfl⟩
    change (α.val (T.coordinateElement i)).im = 0
    rw [hi]
    exact T.real_root _ α
  rw [T.repr_coordinate]
  exact LinearMap.mem_ker.mp (hk ν.property)

/-- Infinitesimal variation adds the same scalar to both entries of
each plane and fixes the unpaired entry, if present. -/
def parameterDirections : Submodule ℂ (Module.Dual ℂ T.cartan.h) where
  carrier := {ν | (∀ j, T.basis.repr ν (a j) = T.basis.repr ν (b j)) ∧
    ∀ k, T.basis.repr ν (d k) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨fun j ↦ by rw [map_add,Finsupp.add_apply,Finsupp.add_apply,hu,hv],
      fun k ↦ by rw [map_add,Finsupp.add_apply,hu',hv',add_zero]⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨fun j ↦ by rw [map_smul,Finsupp.smul_apply,Finsupp.smul_apply,hu],
      fun k ↦ by rw [map_smul,Finsupp.smul_apply,hu',smul_zero]⟩

include hδ in
theorem parameter_difference (y : I → ℝ) :
    μ₀ y - μ₀ 0 ∈ T.parameterDirections hd := by
  constructor
  · intro j
    rw [map_sub,Finsupp.sub_apply,Finsupp.sub_apply,T.parameter_first,T.parameter_second,
      T.parameter_first,T.parameter_second]
    ring
  intro k
  rw [map_sub,Finsupp.sub_apply,T.parameter_unpaired hd hδ,T.parameter_unpaired hd hδ,sub_self]

end ClassicalFPP.SectionEight.DiagonalChamber
