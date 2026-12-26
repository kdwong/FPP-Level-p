import ClassicalFPP.SplitSymplecticEndAdjointTrace
import Mathlib.LinearAlgebra.SymplecticGroup

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I] (i : I)

local notation "V" => I ⊕ I → ℂ
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ

attribute [local instance 100] LieRing.ofAssociativeRing

omit [Fintype I] [DecidableEq I] in
private theorem residualIndex_injective : Function.Injective (residualIndex i) :=
  Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩

theorem endGroup_preserves_perpFunctional (g : M) (hg : g ∈ symplecticGroup I ℂ)
    (hl : g *ᵥ endLine i = endLine i) (v : V) :
    endPerpFunctional i (g *ᵥ v) = endPerpFunctional i v := by
  have ht : g.transpose *ᵥ (J I ℂ *ᵥ endLine i) = J I ℂ *ᵥ endLine i := by
    have h := congrArg (fun a : M => a *ᵥ endLine i) (SymplecticGroup.mem_iff'.mp hg)
    simpa only [← Matrix.mulVec_mulVec, hl] using h
  change (g *ᵥ v) (.inr i) - (g *ᵥ v) (.inl i) = v (.inr i) - v (.inl i)
  rw [← endLine_symplectic_pair, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    ht, endLine_symplectic_pair]

private theorem kernel_image_isotropic (a : M)
    (hp : ∀ v, a *ᵥ v ∈ endPerp i) (hl : a *ᵥ endLine i = 0)
    (hr : a.submatrix (residualIndex i) (residualIndex i) = 0) :
    a.transpose * J I ℂ * a = 0 := by
  have hrow (q) : a (.inr i) q = a (.inl i) q := by
    have h := (endPerp_iff i _).mp (hp (Pi.single q 1))
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using h
  have hcol (p) : a p (.inr i) = -a p (.inl i) := by
    have h : a p (.inl i) + a p (.inr i) = 0 := by
      simpa [endLine, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using congrFun hl p
    exact eq_neg_of_add_eq_zero_right h
  have hoff (j : I) (hj : j ≠ i) (q : I ⊕ I)
      (hql : q ≠ .inl i) (hqr : q ≠ .inr i) :
      a (.inl j) q = 0 ∧ a (.inr j) q = 0 := by
    have hq : ∃ r, residualIndex i r = q := by
      rcases q with q | q
      · exact ⟨.inl ⟨q, fun h => hql (congrArg Sum.inl h)⟩, rfl⟩
      · exact ⟨.inr ⟨q, fun h => hqr (congrArg Sum.inr h)⟩, rfl⟩
    obtain ⟨q, rfl⟩ := hq
    exact ⟨congrArg (fun b => b (.inl ⟨j, hj⟩) q) hr,
      congrArg (fun b => b (.inr ⟨j, hj⟩) q) hr⟩
  apply Matrix.ext
  intro p q
  calc
    (a.transpose * J I ℂ * a) p q =
        ∑ j, (a (.inr j) p * a (.inl j) q - a (.inl j) p * a (.inr j) q) := by
      simp [J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fintype.sum_sum_type, mul_ite, Finset.sum_add_distrib, sub_eq_add_neg]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = i
      · subst j
        rw [hrow, hrow]
        ring
      by_cases hp' : p = .inl i ∨ p = .inr i
      · by_cases hq' : q = .inl i ∨ q = .inr i
        · rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
          · ring
          · rw [hcol (.inr j), hcol (.inl j)]; ring
          · rw [hcol (.inr j), hcol (.inl j)]; ring
          · ring
        · obtain ⟨h₁, h₂⟩ := hoff j hj q (fun h => hq' (.inl h)) (fun h => hq' (.inr h))
          simp [h₁, h₂]
      · obtain ⟨h₁, h₂⟩ := hoff j hj p (fun h => hp' (.inl h)) (fun h => hp' (.inr h))
        simp [h₁, h₂]

theorem endGroup_kernel_sub_one (g : M) (hg : g ∈ symplecticGroup I ℂ)
    (hl : g *ᵥ endLine i = endLine i)
    (hr : g.submatrix (residualIndex i) (residualIndex i) = 1) :
    g - 1 ∈ endNilpotentSpace i := by
  let a := g - 1
  have hga : 1 + a = g := by dsimp [a]; abel
  have ha : a *ᵥ endLine i = 0 := by simp [a, Matrix.sub_mulVec, hl]
  have har : a.submatrix (residualIndex i) (residualIndex i) = 0 := by
    simp only [a, Matrix.submatrix_sub, Pi.sub_apply, hr,
      Matrix.submatrix_one _ (residualIndex_injective i), sub_self]
  have hap (v : V) : a *ᵥ v ∈ endPerp i := by
    change endPerpFunctional i (a *ᵥ v) = 0
    simp only [a, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub,
      endGroup_preserves_perpFunctional i g hg hl, sub_self]
  have hiso := kernel_image_isotropic i a hap ha har
  have he : (1 + a).transpose * J I ℂ * (1 + a) = J I ℂ := by
    rw [hga]
    exact SymplecticGroup.mem_iff'.mp hg
  have hz : a.transpose * J I ℂ + J I ℂ * a = 0 := by
    apply add_left_cancel (a := J I ℂ)
    calc
      J I ℂ + (a.transpose * J I ℂ + J I ℂ * a) =
          (1 + a).transpose * J I ℂ * (1 + a) - a.transpose * J I ℂ * a := by
        simp only [Matrix.transpose_add, Matrix.transpose_one]
        noncomm_ring
      _ = J I ℂ + 0 := by rw [he, hiso]; simp
  apply (endNilpotentSpace_iff i _).mpr
  refine ⟨?_, ha, har⟩
  change a ∈ skewAdjointMatricesSubmodule (J I ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  change a.transpose * J I ℂ = J I ℂ * -a
  rw [Matrix.mul_neg]
  exact eq_neg_of_add_eq_zero_left hz

theorem endNilpotentSpace_square_zero (a : M) (ha : a ∈ endNilpotentSpace i) : a * a = 0 := by
  obtain ⟨u, rfl⟩ := ha
  exact endNilpotentLinear_square_zero i u

theorem endNilpotentSpace_one_add_symplectic (a : M) (ha : a ∈ endNilpotentSpace i) :
    1 + a ∈ symplecticGroup I ℂ := by
  have hs := ((endNilpotentSpace_iff i a).mp ha).1
  change a ∈ skewAdjointMatricesSubmodule (J I ℂ) at hs
  rw [mem_skewAdjointMatricesSubmodule] at hs
  change a.transpose * J I ℂ = J I ℂ * -a at hs
  apply SymplecticGroup.mem_iff'.mpr
  calc
    (1 + a).transpose * J I ℂ * (1 + a) = (J I ℂ + a.transpose * J I ℂ) * (1 + a) := by
      simp [Matrix.transpose_add, Matrix.add_mul]
    _ = J I ℂ * (1 - a * a) := by rw [hs]; noncomm_ring
    _ = J I ℂ := by rw [endNilpotentSpace_square_zero i a ha]; simp

/-- The kernel of the actions on the isotropic line and its symplectic quotient. -/
theorem endGroup_kernel_iff (g : M) :
    (g ∈ symplecticGroup I ℂ ∧ g *ᵥ endLine i = endLine i ∧
      g.submatrix (residualIndex i) (residualIndex i) = 1) ↔
      g - 1 ∈ endNilpotentSpace i := by
  constructor
  · rintro ⟨hg, hl, hr⟩
    exact endGroup_kernel_sub_one i g hg hl hr
  · intro h
    have hg : 1 + (g - 1) = g := by abel
    obtain ⟨_, hl, hr⟩ := (endNilpotentSpace_iff i _).mp h
    refine ⟨hg ▸ endNilpotentSpace_one_add_symplectic i (g - 1) h, ?_, ?_⟩
    · have he := congrArg (fun a : M => a *ᵥ endLine i) hg
      simpa only [Matrix.add_mulVec, Matrix.one_mulVec, hl, add_zero] using he.symm
    · have he := congrArg (fun a : M => a.submatrix (residualIndex i) (residualIndex i)) hg
      simpa only [Matrix.submatrix_add, Pi.add_apply,
        Matrix.submatrix_one _ (residualIndex_injective i), hr, add_zero] using he.symm

theorem endNilpotentSpace_mul_mem (a b : M)
    (ha : a ∈ endNilpotentSpace i) (hb : b ∈ endNilpotentSpace i) :
    a * b ∈ endNilpotentSpace i := by
  have hab : a * b + b * a = 0 := by
    calc
      a * b + b * a = (a + b) * (a + b) - a * a - b * b := by noncomm_ring
      _ = 0 := by rw [endNilpotentSpace_square_zero i _ ((endNilpotentSpace i).add_mem ha hb),
        endNilpotentSpace_square_zero i a ha, endNilpotentSpace_square_zero i b hb]; simp
  obtain ⟨hs, hl, _⟩ := (endNilpotentSpace_iff i a).mp ha
  let p : endLineStabilizer i := ⟨a, hs, 0, by simpa using hl⟩
  have hc : ⁅a, b⁆ ∈ endNilpotentSpace i := by
    have h := (endParabolicAdjoint i p ⟨b, hb⟩).property
    rw [endParabolicAdjoint_apply] at h
    exact h
  have he : a * b = (1 / 2 : ℂ) • ⁅a, b⁆ := by
    change a * b = (1 / 2 : ℂ) • (a * b - b * a)
    calc
      a * b = (1 / 2 : ℂ) • ((a * b + b * a) + (a * b - b * a)) := by module
      _ = _ := by rw [hab, zero_add]
  rw [he]
  exact (endNilpotentSpace i).smul_mem _ hc

/-- The unipotent kernel in the symplectic line parabolic. -/
def endUnipotentSubgroup : Subgroup (symplecticGroup I ℂ) where
  carrier := {g | (g : M) - 1 ∈ endNilpotentSpace i}
  one_mem' := by change (1 : M) - 1 ∈ endNilpotentSpace i; simp
  mul_mem' {g h} hg hh := by
    change (g : M) * (h : M) - 1 ∈ endNilpotentSpace i
    have he : (g : M) * (h : M) - 1 =
        ((g : M) - 1) + ((h : M) - 1) + ((g : M) - 1) * ((h : M) - 1) := by noncomm_ring
    rw [he]
    exact (endNilpotentSpace i).add_mem ((endNilpotentSpace i).add_mem hg hh)
      (endNilpotentSpace_mul_mem i _ _ hg hh)
  inv_mem' {g} hg := by
    have hs := endNilpotentSpace_square_zero i ((g : M) - 1) hg
    have hp : (g : M) * (1 - ((g : M) - 1)) = 1 := by
      calc
        _ = 1 - ((g : M) - 1) * ((g : M) - 1) := by noncomm_ring
        _ = 1 := by rw [hs]; simp
    have hi : (↑g⁻¹ : M) * (g : M) = 1 :=
      congrArg (fun h : symplecticGroup I ℂ => (h : M)) (inv_mul_cancel g)
    have hinv : (↑g⁻¹ : M) = 1 - ((g : M) - 1) := by
      calc
        (↑g⁻¹ : M) = (↑g⁻¹ : M) * 1 := by simp
        _ = (↑g⁻¹ : M) * ((g : M) * (1 - ((g : M) - 1))) := by rw [hp]
        _ = 1 - ((g : M) - 1) := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
    change (↑g⁻¹ : M) - 1 ∈ endNilpotentSpace i
    rw [hinv, show 1 - ((g : M) - 1) - 1 = -((g : M) - 1) by abel]
    exact (endNilpotentSpace i).neg_mem hg

theorem endUnipotentSubgroup_iff (g : symplecticGroup I ℂ) :
    g ∈ endUnipotentSubgroup i ↔ (g : M) *ᵥ endLine i = endLine i ∧
      (g : M).submatrix (residualIndex i) (residualIndex i) = 1 := by
  change (g : M) - 1 ∈ endNilpotentSpace i ↔ _
  exact ⟨fun h => ((endGroup_kernel_iff i (g : M)).mpr h).2,
    fun h => (endGroup_kernel_iff i (g : M)).mp ⟨g.property, h⟩⟩

theorem endUnipotentSubgroup_square_zero (g : endUnipotentSubgroup i) :
    ((g.val : M) - 1) * ((g.val : M) - 1) = 0 :=
  endNilpotentSpace_square_zero i _ g.property

end ClassicalFPP.SplitSymplecticEnd
