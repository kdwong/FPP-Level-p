import ClassicalFPP.SectionEightScalarElement
import ClassicalFPP.SectionEightSplitCentralizer
import ClassicalFPP.SectionEightPlaneCayley
import ClassicalFPP.SectionEightSplitParabolic

/-! The compact scalar on the complementary coordinate of a split Levi. -/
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

/-- Subtract the coroot on each two-plane from the compact scalar.
For even dimension this element vanishes. For odd dimension only the
last coordinate remains. -/
def residualElement : 𝔤 := V₀ - ∑ j : Fin r, T j

theorem coroot_sum_bracket :
    ⁅∑ j, E j,∑ j, A₀ j⁆ = ∑ j : Fin r, T j := by
  rw [sum_lie]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [splitAxis,LieRing.lie_add,lie_self,zero_add,(C.split_triple hd i).lie_e_f]
  intro j _ hj
  exact (C.splitAxis_commute hd i j hj.symm).1

theorem residual_commutes (i : Fin r) :
    ⁅E i,C.residualElement hd⁆ = 0 ∧ ⁅F i,C.residualElement hd⁆ = 0 := by
  have hp : ⁅V₀,E i⁆ = (2:ℂ) • E i := (C.plane_signs (planeFirst hd i) (planeSecond hd i)).1
  have hn : ⁅V₀,F i⁆ = -((2:ℂ) • F i) := (C.plane_signs (planeFirst hd i) (planeSecond hd i)).2
  have hsub (x y z : 𝔤) : ⁅x,y-z⁆ = ⁅x,y⁆ - ⁅x,z⁆ :=
    map_sub (LieAlgebra.ad ℂ (𝔤) x) y z
  have hsum (x : 𝔤) : ⁅x,∑ j : Fin r, T j⁆ = ∑ j : Fin r, ⁅x,T j⁆ :=
    map_sum (LieAlgebra.ad ℂ (𝔤) x) (fun j : Fin r ↦ T j) Finset.univ
  constructor
  · rw [residualElement,hsub,hsum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [← lie_skew (E i) (V₀),← lie_skew (E i) (T i),hp,(C.split_triple hd i).lie_h_e_nsmul,
        two_smul,two_smul,sub_self]
    intro j _ hj
    exact (C.splitCoroot_commute hd i j hj.symm).1
  rw [residualElement,hsub,hsum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← lie_skew (F i) (V₀),← lie_skew (F i) (T i),hn,(C.split_triple hd i).lie_h_f_nsmul,
      two_smul,two_smul,sub_self]
  intro j _ hj
  exact (C.splitCoroot_commute hd i j hj.symm).2

theorem residual_axis (i : Fin r) : ⁅A₀ i,C.residualElement hd⁆ = 0 := by
  rw [splitAxis,add_lie,(C.residual_commutes hd i).1,(C.residual_commutes hd i).2,add_zero]

theorem residual_centralizes : ⁅C.splitElement hd,C.residualElement hd⁆ = 0 := by
  rw [splitElement,sum_lie]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hs (z : ℂ) (x y : 𝔤) : ⁅z • x,y⁆ = z • ⁅x,y⁆ := by
    have hm : ⁅y,z • x⁆ = z • ⁅y,x⁆ := map_smul (LieAlgebra.ad ℂ (𝔤) y) z x
    rw [← lie_skew,hm,← lie_skew x y,smul_neg]
  rw [hs,C.residual_axis,smul_zero]

theorem residual_diagonal :
    C.residualElement hd =
      ((C.scalarElement - ∑ j : Fin r, C.splitCoroot hd j : D.h) : P.k).val := by
  change _ = (P.k.incl.comp D.h.incl) (C.scalarElement - ∑ j : Fin r, C.splitCoroot hd j)
  rw [map_sub,map_sum]
  rfl

theorem residual_coordinates [IsKilling ℂ (ℂ ⊗[ℝ] g)] (i : Fin n) :
    C.coords (C.scalarElement - ∑ j : Fin r, C.splitCoroot hd j) i =
      if i.val < 2*r then 0 else 1 := by
  rw [map_sub,map_sum,Pi.sub_apply,C.scalarElement_coord,Finset.sum_apply]
  have hs : (∑ j : Fin r, C.coords (C.splitCoroot hd j) i) =
      ∑ j : Fin r, (if i.val / 2 = j.val then (1:ℂ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ C.splitCoroot_coords hd j i
  erw [hs]
  split
  · rename_i h
    let j : Fin r := ⟨i.val / 2,by omega⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),if_pos (show i.val / 2 = j.val from rfl),
      sub_self]
    intro k _ hk
    exact if_neg (fun e ↦ hk (Fin.ext e.symm))
  rename_i h
  rw [Finset.sum_eq_zero,sub_zero]
  intro j _
  exact if_neg (by omega)

end ClassicalFPP.SectionEight.StarCoordinates
