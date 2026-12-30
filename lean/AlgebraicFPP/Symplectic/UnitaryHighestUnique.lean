import AlgebraicFPP.Symplectic.PieriProductCoordinates
import AlgebraicFPP.Symplectic.SiegelCompactUnique

/-! Uniqueness of the simple rational type with prescribed compact rows. -/

noncomputable section
open WithConv ClassicalFPP.UnitaryPieri ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFive ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryCompactCoordinates

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] {p q : ℕ}

section Zero

variable (C : UnitaryCompactCoordinates A 0 0)
local notation "B" => ℂ ⊗[ℝ] A
include C

private theorem zero_action {W : Type} [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation A W) (k : (B) →ₐ[ℂ] ℂ) (w : W) :
    atPoint k c w = w := by
  have he : toConv k = 1 := by
    apply C.points.injective
    apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i <;> exact Fin.elim0 i
  change atPoint (toConv k).ofConv c w = _
  rw [he, atPoint_convOne]

private theorem zero_line (τ : CompactType A) :
    Nonempty (ℂ ≃ₗ[ℂ] (Fin τ.dim → ℂ)) := by
  letI := τ.action
  letI := τ.simple.1
  obtain ⟨v,hv⟩ := exists_ne (0 : Fin τ.dim → ℂ)
  let f := LinearMap.toSpanSingleton ℂ (Fin τ.dim → ℂ) v
  have h : Function.Injective f := smul_left_injective ℂ hv
  let S := subcomoduleOfAlgebraicPoints (points_separate_product C) τ.action f.range
    (fun k w hw ↦ by rw [zero_action C]; exact hw)
  have hS : S = ⊤ := (τ.simple.2 S).resolve_left fun e ↦ by
    have hmem : v ∈ S := (show v ∈ f.range from ⟨1,one_smul ℂ v⟩)
    rw [e,TauCeti.Subcomodule.mem_bot] at hmem
    exact hv hmem
  have hs : Function.Surjective f := by
    intro w
    have hw : w ∈ S := by rw [hS]; exact TauCeti.Subcomodule.mem_top w
    exact hw
  exact ⟨LinearEquiv.ofBijective f ⟨h,hs⟩⟩

private theorem zero_unique (τ δ : CompactType A) :
    UnitaryMatrixCoordinates.CompactTypesEquivalent τ δ := by
  obtain ⟨e⟩ := zero_line C τ
  obtain ⟨f⟩ := zero_line C δ
  refine ⟨e.symm.trans f,?_⟩
  symm
  apply colinear_of_algebraicPoints (points_separate_product C)
  intro k v
  rw [zero_action C,zero_action C]

end Zero

theorem highest_unique (C : UnitaryCompactCoordinates A p q)
    (τ δ : CompactType A) (μ : UnitaryWeight p q)
    (hτ : C.HasHighestWeight τ μ) (hδ : C.HasHighestWeight δ μ) :
    UnitaryMatrixCoordinates.CompactTypesEquivalent τ δ := by
  by_cases h : Nonempty (Fin p ⊕ Fin q)
  · obtain ⟨i⟩ := h
    exact C.unique_of_change (compactUnitaryFactorCoordinates p q)
      (siegelCompact_unique (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) i) τ δ μ hτ hδ
  have hp : p = 0 := Nat.eq_zero_of_not_pos fun h₀ ↦ h ⟨.inl ⟨0,h₀⟩⟩
  have hq : q = 0 := Nat.eq_zero_of_not_pos fun h₀ ↦ h ⟨.inr ⟨0,h₀⟩⟩
  subst p q
  exact zero_unique C τ δ

end ClassicalFPP.UnitaryCompactCoordinates
