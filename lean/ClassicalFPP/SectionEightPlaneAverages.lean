import ClassicalFPP.SectionEightOrdinaryCartan
import ClassicalFPP.SectionEightScalarElement
import ClassicalFPP.SectionEightPlaneCayley

/-! Splitting a diagonal element into the coroot directions and their joint centralizer. -/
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
variable (hd : n = 2*r + δ)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "E₀" i:arg => C.splitPositive hd i
local notation "F₀" i:arg => C.splitNegative hd i
local notation "H₀" i:arg => T.embed (C.splitCoroot hd i)
local notation "A₀" i:arg => C.splitAxis hd i

/-- The sum of the two coordinates in the given plane. -/
def planeSum (j : Fin r) : Module.Dual ℂ T.cartan.h :=
  T.basis (a j) + T.basis (b j)

theorem planeSum_apply (j : Fin r) (Z : T.cartan.h) :
    T.planeSum hd j Z = C.coords (T.embed.symm Z) (a j) + C.coords (T.embed.symm Z) (b j) := by
  rw [planeSum,LinearMap.add_apply,T.basis_apply,T.basis_apply,C.basis_apply,C.basis_apply]

theorem planeSum_coroot (i j : Fin r) :
    T.planeSum hd i (H₀ j) = if i = j then 2 else 0 := by
  rw [T.planeSum_apply,T.embed.symm_apply_apply,C.splitCoroot_coords,C.splitCoroot_coords]
  have ha : (a i).val / 2 = i.val := by change 2*i.val/2 = i.val; omega
  have hb : (b i).val / 2 = i.val := by change (2*i.val+1)/2 = i.val; omega
  rw [ha,hb]
  by_cases he : i = j
  · subst j
    norm_num
  have hne : i.val ≠ j.val := fun h ↦ he (Fin.ext h)
  simp [he,hne]

theorem planeSum_zero_commute (Z : T.cartan.h) (j : Fin r) (h : T.planeSum hd j Z = 0) :
    ⁅E₀ j,Z.val⁆ = 0 ∧ ⁅F₀ j,Z.val⁆ = 0 := by
  obtain ⟨X,rfl⟩ := T.embed.surjective Z
  change T.planeSum hd j (T.embed X) = 0 at h
  rw [T.planeSum_apply,T.embed.symm_apply_apply] at h
  obtain ⟨h₁,h₂⟩ := C.plane_weights (a j) (b j) X
  rw [h,zero_smul] at h₁
  rw [h,neg_zero,zero_smul] at h₂
  change ⁅C.positivePlane (a j) (b j),((X : P.k) : 𝔤)⁆ = 0 ∧
    ⁅C.negativePlane (a j) (b j),((X : P.k) : 𝔤)⁆ = 0
  constructor
  · rw [← lie_skew,h₁,neg_zero]
  rw [← lie_skew,h₂,neg_zero]

theorem planeSum_residual (Z : T.cartan.h) (i : Fin r) :
    T.planeSum hd i (Z - ∑ j, (T.planeSum hd j Z / 2) • H₀ j) = 0 := by
  rw [map_sub,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul,T.planeSum_coroot,if_pos rfl,smul_eq_mul,div_mul_cancel₀ _ (by norm_num),sub_self]
  intro j _ hj
  rw [map_smul,T.planeSum_coroot,if_neg hj.symm,smul_zero]

/-- A linear functional vanishing on the joint centralizer is recovered
from its values on the compact coroots of the planes. -/
theorem planeSum_expansion (f : Module.Dual ℂ T.cartan.h)
    (hf : ∀ Z : T.cartan.h, (∀ j, ⁅E₀ j,Z.val⁆ = 0 ∧ ⁅F₀ j,Z.val⁆ = 0) → f Z = 0)
    (Z : T.cartan.h) : f Z = ∑ j, (T.planeSum hd j Z / 2) * f (H₀ j) := by
  have h := hf _ (fun j ↦ T.planeSum_zero_commute hd _ j (T.planeSum_residual hd Z j))
  rw [map_sub,map_sum,sub_eq_zero] at h
  simpa only [map_smul,smul_eq_mul] using h

end ClassicalFPP.SectionEight.DiagonalChamber
