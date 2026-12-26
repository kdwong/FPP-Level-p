import ClassicalFPP.SectionSixRootGeometry
import Mathlib.LinearAlgebra.RootSystem.Basic

/-! Coordinate reflections preserving the full orthogonal root sets. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]

theorem orthogonal_sign_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem mapsTo_rootSetD_of_signed_basis (e : Basis I ℝ V) (f : V →ₗ[ℝ] V)
    (σ : I ↪ I) (s : I → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, f (e i) = s i • e (σ i)) : Set.MapsTo f (rootSetD e) (rootSetD e) := by
  rintro _ ⟨i, j, hij, a, b, ha, hb, rfl⟩
  refine ⟨σ i, σ j, fun he ↦ hij (σ.injective he), a * s i, b * s j,
    orthogonal_sign_mul ha (hs i), orthogonal_sign_mul hb (hs j), ?_⟩
  simp only [map_add, map_smul, hf, smul_smul]

theorem mapsTo_rootSetB_of_signed_basis (e : Basis I ℝ V) (f : V →ₗ[ℝ] V)
    (σ : I ↪ I) (s : I → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, f (e i) = s i • e (σ i)) : Set.MapsTo f (rootSetB e) (rootSetB e) := by
  rintro _ (⟨i, a, ha, rfl⟩ | hlong)
  · exact Or.inl ⟨σ i, a * s i, orthogonal_sign_mul ha (hs i), by
      simp only [map_smul, hf, smul_smul]⟩
  · exact Or.inr (mapsTo_rootSetD_of_signed_basis e f σ s hs hf hlong)

theorem coordinate_short_reflection_basis (e : Basis I ℝ V) (i k : I) :
    Module.preReflection (e i) (2 • e.coord i) (e k) =
      (if k = i then (-1 : ℝ) else 1) • e k := by
  by_cases h : k = i
  · subst k
    simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, two_smul]
    module
  · simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, h, Ne.symm h]

theorem coordinate_difference_reflection_basis (e : Basis I ℝ V) (i j : I) (hij : i ≠ j) (k : I) :
    Module.preReflection (e i - e j) (e.coord i - e.coord j) (e k) = e (Equiv.swap i j k) := by
  by_cases hi : k = i
  · subst k
    simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · by_cases hj : k = j
    · subst k
      simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
    · simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply,
        hi, Ne.symm hi, hj, Ne.symm hj, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem coordinate_sum_reflection_basis (e : Basis I ℝ V) (i j : I) (hij : i ≠ j) (k : I) :
    Module.preReflection (e i + e j) (e.coord i + e.coord j) (e k) =
      (if k = i ∨ k = j then (-1 : ℝ) else 1) • e (Equiv.swap i j k) := by
  by_cases hi : k = i
  · subst k
    simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · by_cases hj : k = j
    · subst k
      simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
    · simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply,
        hi, Ne.symm hi, hj, Ne.symm hj, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem coordinate_short_reflection_preserves_B (e : Basis I ℝ V) (i : I) :
    Set.MapsTo (Module.preReflection (e i) (2 • e.coord i)) (rootSetB e) (rootSetB e) := by
  apply mapsTo_rootSetB_of_signed_basis e _ (Function.Embedding.refl I)
    (fun k ↦ if k = i then -1 else 1)
  · intro k
    split_ifs <;> simp
  · exact coordinate_short_reflection_basis e i

theorem coordinate_difference_reflection_preserves_D (e : Basis I ℝ V) (i j : I) (hij : i ≠ j) :
    Set.MapsTo (Module.preReflection (e i - e j) (e.coord i - e.coord j))
      (rootSetD e) (rootSetD e) := by
  apply mapsTo_rootSetD_of_signed_basis e _ (Equiv.swap i j).toEmbedding (fun _ ↦ 1)
  · intro k
    exact Or.inl rfl
  · intro k
    change _ = (1 : ℝ) • e (Equiv.swap i j k)
    simpa only [one_smul] using coordinate_difference_reflection_basis e i j hij k

theorem coordinate_difference_reflection_preserves_B (e : Basis I ℝ V) (i j : I) (hij : i ≠ j) :
    Set.MapsTo (Module.preReflection (e i - e j) (e.coord i - e.coord j))
      (rootSetB e) (rootSetB e) := by
  apply mapsTo_rootSetB_of_signed_basis e _ (Equiv.swap i j).toEmbedding (fun _ ↦ 1)
  · intro k
    exact Or.inl rfl
  · intro k
    change _ = (1 : ℝ) • e (Equiv.swap i j k)
    simpa only [one_smul] using coordinate_difference_reflection_basis e i j hij k

theorem coordinate_sum_reflection_preserves_D (e : Basis I ℝ V) (i j : I) (hij : i ≠ j) :
    Set.MapsTo (Module.preReflection (e i + e j) (e.coord i + e.coord j))
      (rootSetD e) (rootSetD e) := by
  apply mapsTo_rootSetD_of_signed_basis e _ (Equiv.swap i j).toEmbedding
    (fun k ↦ if k = i ∨ k = j then -1 else 1)
  · intro k
    split_ifs <;> simp
  · exact coordinate_sum_reflection_basis e i j hij

theorem coordinate_sum_reflection_preserves_B (e : Basis I ℝ V) (i j : I) (hij : i ≠ j) :
    Set.MapsTo (Module.preReflection (e i + e j) (e.coord i + e.coord j))
      (rootSetB e) (rootSetB e) := by
  apply mapsTo_rootSetB_of_signed_basis e _ (Equiv.swap i j).toEmbedding
    (fun k ↦ if k = i ∨ k = j then -1 else 1)
  · intro k
    split_ifs <;> simp
  · exact coordinate_sum_reflection_basis e i j hij

end ClassicalFPP.SectionSix
