import ClassicalFPP.SectionSixCompactAction
import ClassicalFPP.RationalCompactForms
import Mathlib.LinearAlgebra.Projection

/-! The resolution of the identity by the compact constituents of a tensor product. -/

noncomputable section

open Representation Module
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

/-- A family of pairwise orthogonal spaces spanning a positive
Hermitian space determines the projections onto its members. -/
theorem orthogonal_resolution (S : ι → Submodule ℂ V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hspan : (⨆ i, S i) = ⊤)
    (ho : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, B x y = 0) :
    ∃ P : ι → End ℂ V, (∑ i, P i) = LinearMap.id ∧
      (∀ i x, P i x ∈ S i) ∧ ∀ i x, B x (P i x) = B (P i x) (P i x) := by
  let T := fun i ↦ ⨆ j, ⨆ (_ : j ≠ i), S j
  have hz (i : ι) (x : V) (hx : x ∈ T i) (y : V) (hy : y ∈ S i) : B x y = 0 := by
    refine Submodule.iSup_induction (motive := fun u ↦ B u y = 0) _ hx ?_
      (by simp) (fun v w h₁ h₂ ↦ by simp [h₁, h₂])
    intro j v hv
    exact Submodule.iSup_induction (motive := fun u ↦ B u y = 0) _ hv
      (fun h w hw ↦ ho j i h w hw y hy) (by simp) (fun v w h₁ h₂ ↦ by simp [h₁, h₂])
  have hc (i : ι) : IsCompl (S i) (T i) := by
    constructor
    · refine Submodule.disjoint_def.mpr fun x hx hx' ↦ ?_
      by_contra hn
      exact (hB x hn).ne (by rw [hz i x hx' x hx, Complex.zero_re])
    · apply codisjoint_iff.mpr
      apply top_unique
      rw [← hspan]
      refine iSup_le fun j ↦ ?_
      by_cases h : j = i
      · rw [h]; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le h le_rfl))
  let P := fun i ↦ (S i).subtype.comp ((S i).projectionOnto (T i) (hc i))
  have hP (i : ι) (x : V) : P i x ∈ S i := ((S i).projectionOnto (T i) (hc i) x).property
  refine ⟨P, ?_, hP, fun i x ↦ sub_eq_zero.mp ?_⟩
  · apply LinearMap.ext
    intro x
    have hx : x ∈ ⨆ i, S i := by rw [hspan]; trivial
    refine Submodule.iSup_induction (motive := fun v ↦ (∑ i, P i) v = LinearMap.id v)
      _ hx ?_ (by simp) (fun v w h₁ h₂ ↦ by rw [map_add, h₁, h₂, map_add])
    intro i v hv
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp only [P, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left (hc i) hv,
        Submodule.subtype_apply, LinearMap.id_apply]
    · intro j _ hij
      have ht : v ∈ T j := (le_iSup_of_le i (le_iSup_of_le hij.symm le_rfl) : S i ≤ T j) hv
      rw [show P j v = (S j).subtype ((S j).projectionOnto (T j) (hc j) v) from rfl,
        (Submodule.projectionOnto_apply_eq_zero_iff (hc j)).mpr ht, map_zero]
    · simp
  · have h := hz i (x - P i x) (Submodule.sub_projection_mem (hc i) x) (P i x) (hP i x)
    simpa only [map_sub, LinearMap.sub_apply] using h

open RationalComodule
variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

/-- Inequivalent compact types give the required orthogonal resolution
for any invariant positive form on their sum. -/
theorem compact_resolution (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (τ : ι → CompactType A) (ρ : Representation ℂ K V)
    (hd : ∀ i j, i ≠ j → IsEmpty ((typeAt κ (τ i)).Equiv (typeAt κ (τ j))))
    (hfull : (⨆ i, isotypic (typeAt κ (τ i)) ρ) = ⊤)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hp : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hi : ∀ k x y, B (ρ k x) (ρ k y) = B x y) :
    ∃ P : ι → End ℂ V, (∑ i, P i) = LinearMap.id ∧
      (∀ i x, P i x ∈ isotypic (typeAt κ (τ i)) ρ) ∧
      ∀ i x, B x (P i x) = B (P i x) (P i x) := by
  apply orthogonal_resolution (fun i ↦ isotypic (typeAt κ (τ i)) ρ) B hp hfull
  intro i j hij x hx y hy
  let : IsIrreducible (typeAt κ (τ i)) :=
    restriction_irreducible κ hsep (τ i).action (τ i).simple
  let : IsIrreducible (typeAt κ (τ j)) :=
    restriction_irreducible κ hsep (τ j).action (τ j).simple
  let := hd i j hij
  obtain ⟨p, hs, hinv, hp⟩ := exists_positive_invariant_form_of_compactPoints κ hc (τ j).action
  exact isotypic_orthogonal_of_positive_reference (typeAt κ (τ i)) (typeAt κ (τ j))
    p hs hp hinv ρ B hi x y hx hy

end ClassicalFPP.SectionSix
