import ClassicalFPP.SectionEightPlaneCommuting
import ClassicalFPP.SectionEightPlaneNilpotence
import ClassicalFPP.SimultaneousCayley

/-! A single inner automorphism for all the quaternionic planes. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open InnerConjugacy

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {x : Fin n → ℝ}
local notation "𝔤" => ℂ ⊗[ℝ] g

namespace StarCoordinates
variable (C : StarCoordinates D n) (hd : n = 2*r + δ)

def splitElement : 𝔤 := ∑ j : Fin r, ((r:ℂ) - j.val) • C.splitAxis hd j

theorem splitCoroot_coords (j : Fin r) (i : Fin n) :
    C.coords (C.splitCoroot hd j) i = if i.val / 2 = j.val then 1 else 0 := by
  rw [splitCoroot,planeCoroot,C.coords.apply_symm_apply,Pi.add_apply,
    Pi.single_apply,Pi.single_apply]
  simp only [on_plane_iff hd j i]
  by_cases h : i = planeFirst hd j
  · subst i
    simp [planeFirst_ne_planeSecond hd j]
  simp [h]

theorem splitHeight_sum (hδ : δ ≤ 1) :
    C.diagonalElement (splitHeight r) =
      ∑ j : Fin r, ((r:ℂ) - j.val) • C.splitCoroot hd j := by
  apply C.coords.injective
  rw [map_sum]
  ext i : 1
  rw [diagonalElement,C.coords.apply_symm_apply,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,C.splitCoroot_coords,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases h : i.val / 2 < r
  · let k : Fin r := ⟨i.val / 2,h⟩
    rw [Finset.sum_eq_single k]
    · rw [if_pos (show i.val / 2 = k.val from rfl)]
      simp [splitHeight,k]
    · intro j _ hj
      rw [if_neg (fun e ↦ hj (Fin.ext e.symm))]
    simp
  have he : i.val / 2 = r := by omega
  rw [Finset.sum_eq_zero]
  · simp [splitHeight,he]
  intro j _
  rw [if_neg (by omega)]

theorem cayley_splitElement (hδ : δ ≤ 1) (U : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤))
    (hu : ∀ j, U (C.splitAxis hd j) = ((C.splitCoroot hd j : P.k) : 𝔤)) :
    U (C.splitElement hd) = ((C.diagonalElement (splitHeight r) : P.k) : 𝔤) := by
  rw [splitElement,map_sum,C.splitHeight_sum hd hδ]
  change _ = (P.k.incl.comp D.h.incl) (∑ j : Fin r, ((r:ℂ) - j.val) • C.splitCoroot hd j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,hu]
  rfl

end StarCoordinates

namespace DiagonalChamber

variable {C : StarCoordinates D n} (T : DiagonalChamber C x)

include T in
/-- Diagonalization of the split generators, fixing the joint centralizer
of the rank-one subalgebras and the enveloping center. -/
theorem exists_plane_cayley (hd : n = 2*r + δ) (hδ : δ ≤ 1) :
    ∃ U : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤), FixesCenter U ∧
      (∀ j, U (C.splitAxis hd j) = ((C.splitCoroot hd j : P.k) : 𝔤)) ∧
      U (C.splitElement hd) = (T.element (splitHeight r)).val ∧
      ∀ v : 𝔤, (∀ j, ⁅C.splitPositive hd j,v⁆ = 0 ∧ ⁅C.splitNegative hd j,v⁆ = 0) →
        U v = v := by
  obtain ⟨U,hU,hj,hv⟩ := simultaneous_cayley
    (fun i ↦ ((C.splitCoroot hd i : P.k) : 𝔤)) (C.splitPositive hd) (C.splitNegative hd)
    (C.split_triple hd)
    (fun j ↦ (T.plane_nilpotent (planeFirst hd j) (planeSecond hd j)).1)
    (fun j ↦ (T.plane_nilpotent (planeFirst hd j) (planeSecond hd j)).2)
    (C.splitAxis_commute hd) (C.splitCoroot_commute hd) Finset.univ
  have he : ∀ j, U (C.splitAxis hd j) = ((C.splitCoroot hd j : P.k) : 𝔤) :=
    fun j ↦ hj j (Finset.mem_univ j)
  exact ⟨U,hU,he,C.cayley_splitElement hd hδ U he,fun v h ↦ hv v (fun j _ ↦ h j)⟩

end DiagonalChamber
end ClassicalFPP.SectionEight
