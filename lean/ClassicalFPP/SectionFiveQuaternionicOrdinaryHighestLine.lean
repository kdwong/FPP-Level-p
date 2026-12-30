import ClassicalFPP.SectionFiveQuaternionicOrdinarySymplecticAction
import ClassicalFPP.SymmetricPowerEigenline
import ClassicalFPP.TensorEigenline

/-! Prescribed diagonal points single out the actual inducing highest lines. -/

noncomputable section
open Matrix ClassicalFPP.RationalComodule Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private def diagonalTwo : ℂˣ := Units.mk0 2 (by norm_num)

private theorem binary_tensor_top_unique (k : ℕ) (f : Fin k → Fin 2)
    (hf : (∏ i, if f i = 0 then (2 : ℂ) else (2 : ℂ)⁻¹) = (2 : ℂ) ^ k) :
    f = fun _ ↦ 0 := by
  let S := Finset.univ.filter (fun i ↦ f i = 0)
  have he : (2 : ℂ) ^ k * (∏ i, if f i = 0 then (2 : ℂ) else (2 : ℂ)⁻¹) =
      (2 : ℂ) ^ (2 * S.card) := by
    calc
      _ = ∏ i, (2 : ℂ) * (if f i = 0 then (2 : ℂ) else (2 : ℂ)⁻¹) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ = ∏ i, if f i = 0 then (2 : ℂ) ^ 2 else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        split_ifs <;> norm_num [pow_two]
      _ = (2 : ℂ) ^ (2 * S.card) := by
        simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one, ← pow_mul]
        rfl
  rw [hf, ← pow_add] at he
  have hn : (2 : ℕ) ^ (k + k) = 2 ^ (2 * S.card) := by exact_mod_cast he
  have hc := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hn
  have hs : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by simp only [Finset.card_fin]; omega)
  funext i
  have hi : i ∈ S := hs.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

private theorem symmetric_diagonalTwo_eigenline (k : ℕ) :
    Module.End.eigenspace (symmetricPowerLinearMap
      (symplecticLinePairAction (symplecticDiagonalMatrix (fun _ : Fin 1 ↦ diagonalTwo))) k)
      ((2 : ℂ) ^ k) = ℂ ∙ quaternionicLineComplexHighest k := by
  let b := Module.Basis.finTwoProd ℂ
  let a := fun j : Fin 2 ↦ if j = 0 then (2 : ℂ) else (2 : ℂ)⁻¹
  let T := symplecticLinePairAction (symplecticDiagonalMatrix (fun _ : Fin 1 ↦ diagonalTwo))
  have hb (j : Fin 2) : T (b j) = a j • b j := by
    fin_cases j <;> simp [T, b, a, symplecticLinePairAction, symplecticDiagonalMatrix, diagonalTwo]
  have hT (f : Fin k → Fin 2) :
      symmetricPowerLinearMap T k (SymmetricPower.tprod ℂ (b ∘ f)) =
        (∏ i, a (f i)) • SymmetricPower.tprod ℂ (b ∘ f) := by
    exact (symmetricPowerLinearMap_tprod T k (b ∘ f)).trans
      ((congrArg (SymmetricPower.tprod ℂ) (funext (fun i ↦ hb (f i)))).trans
        ((SymmetricPower.tprod ℂ).map_smul_univ (fun i ↦ a (f i)) (b ∘ f)))
  simpa only [a, b, if_pos rfl, Module.Basis.finTwoProd_zero, quaternionicLineComplexHighest] using
    symmetricPower_eigenspace_eq_span b k a 0 (symmetricPowerLinearMap T k) hT
      (fun f hf ↦ binary_tensor_top_unique k f (by simpa only [a, if_pos rfl] using hf))

private theorem eigenspace_line_of_coordinates
    {V₀ W₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
    (e : V₀ ≃ₗ[ℂ] W₀) (T : Module.End ℂ V₀) (S : Module.End ℂ W₀)
    (a : ℂ) (v : W₀) (he : ∀ x, e (T x) = S (e x))
    (hs : S.eigenspace a = ℂ ∙ v) : T.eigenspace a = ℂ ∙ e.symm v := by
  have hm : (T.eigenspace a).map e.toLinearMap = S.eigenspace a := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact (he x).symm.trans ((congrArg e (Module.End.mem_eigenspace_iff.mp hx)).trans (map_smul e a x))
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      apply Module.End.mem_eigenspace_iff.mpr
      apply e.injective
      rw [he, e.apply_symm_apply, map_smul, e.apply_symm_apply]
      exact Module.End.mem_eigenspace_iff.mp hw
  apply (Submodule.map_injective_of_injective e.injective)
  simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using hm.trans hs

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The actual diagonal point varying only the prescribed paired line. -/
def quaternionicResidualOrdinaryAxisPoint (i : Fin s) (z : ℂˣ) : B →ₐ[ℂ] ℂ :=
  quaternionicResidualOrdinaryDiagonalPoint s m (fun j ↦ if j = i then z else 1) (fun _ ↦ 1)

/-- The positive diagonal element with eigenvalues two and one half
singles out exactly the prescribed highest line of the actual coefficient. -/
theorem quaternionicResidualOrdinarySymmetricLine_axis_eigenline (i : Fin s) (k : ℕ) :
    Module.End.eigenspace (atPoint (quaternionicResidualOrdinaryAxisPoint s m i diagonalTwo)
      (quaternionicResidualOrdinarySymmetricLine s m i k).coaction) ((2 : ℂ) ^ k) =
      ℂ ∙ quaternionicResidualOrdinarySymmetricLineHighest s m i k := by
  apply eigenspace_line_of_coordinates
    (quaternionicResidualOrdinarySymmetricLineCoordinates s m i k) _ _ _ _ _
    (symmetric_diagonalTwo_eigenline k)
  intro v
  have h := quaternionicResidualOrdinarySymmetricLineCoordinates_atSymplecticProduct s m
    (fun j ↦ ⟨symplecticDiagonalMatrix (fun _ : Fin 1 ↦ if j = i then diagonalTwo else 1), symplecticDiagonalMatrix_mem _⟩,
      ⟨symplecticDiagonalMatrix (fun _ : Fin m ↦ 1), symplecticDiagonalMatrix_mem _⟩) i k v
  simpa only [quaternionicResidualOrdinaryAxisPoint, quaternionicResidualOrdinaryDiagonalPoint,
    if_pos rfl, ite_true] using h

/-- In a tensor product with any other coefficient, the same diagonal
eigenvalue forces the first factor onto its prescribed highest line. -/
theorem quaternionicResidualOrdinarySymmetricLine_axis_tensor
    (i : Fin s) (k : ℕ) {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀]
    (t : (quaternionicResidualOrdinarySymmetricLine s m i k).V ⊗[ℂ] V₀)
    (ht : TensorProduct.map
      (atPoint (quaternionicResidualOrdinaryAxisPoint s m i diagonalTwo)
        (quaternionicResidualOrdinarySymmetricLine s m i k).coaction)
      LinearMap.id t = ((2 : ℂ) ^ k) • t) :
    ∃ v : V₀, t = quaternionicResidualOrdinarySymmetricLineHighest s m i k ⊗ₜ[ℂ] v :=
  tensor_eigenline_of_eigenspace _ _ _
    (quaternionicResidualOrdinarySymmetricLine_axis_eigenline s m i k) t ht

end ClassicalFPP.SectionFive
