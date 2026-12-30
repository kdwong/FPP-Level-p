import ClassicalFPP.SectionEightPlaneTrace

/-! The diagonal positive system refining the minimal parabolic grading. -/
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

/-- A strictly decreasing positive sequence defining the usual type D positive roots. -/
def ordinaryHeight (i : Fin n) : ℝ := (n:ℝ) - i.val

theorem ordinaryHeight_pos (i : Fin n) : 0 < ordinaryHeight i :=
  sub_pos.mpr (by exact_mod_cast i.isLt)

theorem ordinaryHeight_strict : StrictAnti (ordinaryHeight (n := n)) := by
  intro i j h
  exact sub_lt_sub_left (by exact_mod_cast (show i.val < j.val from h)) _

local notation "Y" => T.element (ordinaryHeight (n := n))

theorem ordinary_regular (α : T.cartan.h.root) : (α.val (Y)).re ≠ 0 := by
  have hm : T.cartan.rootSystem.root α ∈ Set.range T.cartan.rootSystem.root := ⟨_,rfl⟩
  rw [T.root_range] at hm
  change (T.cartan.rootSystem.root α (Y)).re ≠ 0
  rcases hm.2 with ⟨⟨i⟩,_⟩|⟨i,j,hij,he|he|he⟩
  · exact Fin.elim0 i
  · rw [he,LinearMap.sub_apply,T.basis_element,T.basis_element,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re]
    exact sub_ne_zero.mpr (ordinaryHeight_strict.injective.ne hij)
  · rw [he,LinearMap.add_apply,T.basis_element,T.basis_element,Complex.add_re,
      Complex.ofReal_re,Complex.ofReal_re]
    exact (add_pos (ordinaryHeight_pos i) (ordinaryHeight_pos j)).ne'
  rw [he,LinearMap.neg_apply,LinearMap.add_apply,T.basis_element,T.basis_element,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]
  exact neg_ne_zero.mpr (add_pos (ordinaryHeight_pos i) (ordinaryHeight_pos j)).ne'

def ordinaryCartan : PositiveCartan (𝔤) where
  h := T.cartan.h
  isCartan := T.cartan.isCartan
  positiveElement := Y
  regular := T.ordinary_regular

theorem ordinary_rho (Z : T.cartan.h) :
    T.ordinaryCartan.rho Z = ∑ i, ((n:ℂ) - 1 - i.val) * T.basis i Z := by
  have hs : StrictAnti (fun i ↦ (T.basis i (Y)).re) := by
    intro i j hij
    simp only [T.basis_element,Complex.ofReal_re]
    exact ordinaryHeight_strict hij
  have hp (i) : 0 < (T.basis i (Y)).re := by
    rw [T.basis_element,Complex.ofReal_re]
    exact ordinaryHeight_pos i
  have h := split_positive_sum T.basis (Y) T.cartan.rootSystem.root T.root_range
    T.cartan.rootSystem.root.injective hs.antitone (fun i ↦ (hp i).le) Z
    (fun i j h ↦ congrArg (fun k ↦ T.basis k Z) (hs.injective h))
    (fun i h ↦ ((hp i).ne' h).elim)
  rw [PositiveCartan.rho,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  change 1/2 * (∑ α ∈ Finset.univ.filter (fun α : T.cartan.h.root ↦
    0 < (T.cartan.rootSystem.root α (Y)).re), T.cartan.rootSystem.root α Z) = _
  rw [h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end ClassicalFPP.SectionEight.DiagonalChamber
