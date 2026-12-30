import ClassicalFPP.SectionEightInducingWeight

/-! Coefficients of the inducing weight and of the full half-sum. -/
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
variable (hd : n = 2*(r+1) + δ)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "E₀" i:arg => C.splitPositive hd i
local notation "F₀" i:arg => C.splitNegative hd i
local notation "H₀" i:arg => T.embed (C.splitCoroot hd i)
local notation "A₀" i:arg => C.splitAxis hd i
variable (hδ : δ ≤ 1) (t : ℂ) (ξ : Fin (r+1) → ℝ)
local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "H" => T.element (splitHeight (r+1))
local notation "W" => T.inducingWeight hd t ξ

def coordinateElement (i : Fin n) : T.cartan.h :=
  T.embed (C.coords.symm (Pi.single i 1))

theorem basis_coordinate (i j : Fin n) :
    T.basis j (T.coordinateElement i) = if j = i then 1 else 0 := by
  rw [coordinateElement,T.basis_apply,T.embed.symm_apply_apply,C.basis_apply,
    C.coords.apply_symm_apply,Pi.single_apply]

theorem repr_coordinate (μ : Module.Dual ℂ T.cartan.h) (i : Fin n) :
    T.basis.repr μ i = μ (T.coordinateElement i) := by
  have h := DFunLike.congr_fun (T.basis.sum_repr μ) (T.coordinateElement i)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,T.basis_coordinate,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  exact h

theorem rho_repr (i : Fin n) :
    T.basis.repr T.ordinaryCartan.rho i = (n:ℂ) - 1 - i.val := by
  refine (T.repr_coordinate _ i).trans ((T.ordinary_rho (T.coordinateElement i)).trans ?_)
  simp [T.basis_coordinate,mul_ite]

theorem planeSum_coordinate (j : I) (i : Fin n) :
    T.planeSum hd j (T.coordinateElement i) = if i.val / 2 = j.val then 1 else 0 := by
  rw [planeSum,LinearMap.add_apply,T.basis_coordinate,T.basis_coordinate]
  simp only [on_plane_iff hd j i]
  by_cases hi : i = a j
  · subst i
    simp [(planeFirst_ne_planeSecond hd j).symm]
  by_cases hj : i = b j
  · subst i
    simp [planeFirst_ne_planeSecond hd j]
  simp [hi,Ne.symm hi,hj,Ne.symm hj]

theorem inducing_repr (i : Fin n) :
    T.basis.repr (W) i = t +
      ∑ j : I, if i.val / 2 = j.val then shiftedExponent δ ξ j - t else 0 := by
  rw [T.repr_coordinate,inducingWeight,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.sum_apply]
  simp only [T.basis_coordinate,Finset.sum_ite_eq',Finset.mem_univ,if_true,smul_eq_mul,
    LinearMap.smul_apply,T.planeSum_coordinate,mul_ite,mul_zero,mul_one]

theorem inducing_repr_plane (i : Fin n) (j : I) (h : i.val / 2 = j.val) :
    T.basis.repr (W) i = shiftedExponent δ ξ j := by
  rw [T.inducing_repr,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [if_pos h,add_comm,sub_add_cancel]
  intro k _ hk
  exact if_neg (fun he ↦ hk (Fin.ext (he.symm.trans h)))

end ClassicalFPP.SectionEight.DiagonalChamber
