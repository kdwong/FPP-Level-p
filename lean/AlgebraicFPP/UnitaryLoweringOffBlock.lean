import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryLoweringEntries
import AlgebraicFPP.UnitaryLoweringBrackets

/-! Annihilation by one of the two compact roots between different blocks. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
local notation "Uₗ" => UniversalEnvelopingAlgebra ℂ Q.levi
local notation "Uₐ" => UniversalEnvelopingAlgebra ℂ g
local notation "ιₗ" => UniversalEnvelopingAlgebra.ι ℂ (L := Q.levi)
local notation "ιₐ" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
variable {s : ℂ} {a : UniversalEnvelopingAlgebra ℂ Q.levi} {b b' : Fin d.length → Bool}

/-- A root vector commutes with all lowering units if its column
misses their target and its row misses their source. -/
theorem lowering_vanishes_at_single (hs : s*s = 1)
    (hm : a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s))))
    (u v : I)
    (hu : d.coordinateBlock u ≠ k ∨ (if UnitarySection.row p q u then (-1 : ℂ) else 1) ≠ s)
    (hv : d.coordinateBlock v ≠ k ∨ (if UnitarySection.row p q v then (-1 : ℂ) else 1) ≠ -s) :
    ⁅ιₐ (C.lie.symm (single u v 1)),Q.leviToAmbient a⁆ = 0 := by
  apply Q.lowering_commutes k hm
  intro i j
  let X := C.lie (Q.definiteUnit k (-s) s i j).val
  have h₁ (l : I) : X v l = 0 := by
    by_contra h
    obtain ⟨hb,_,ht,_⟩ := Q.lowering_entries k hs i j v l h
    exact hv.elim (fun e ↦ e hb) (fun e ↦ e ht)
  have h₂ (l : I) : X l u = 0 := by
    by_contra h
    obtain ⟨_,hb,_,ht⟩ := Q.lowering_entries k hs i j l u h
    exact hu.elim (fun e ↦ e hb) (fun e ↦ e ht)
  apply C.lie.injective
  change C.lie ⁅C.lie.symm (single u v 1), (Q.definiteUnit k (-s) s i j).val⁆ = C.lie 0
  rw [LieEquiv.map_lie,C.lie.apply_symm_apply,map_zero,Ring.lie_def,sub_eq_zero]
  change single u v 1 * X = X * single u v 1
  ext i' j'
  trans (0 : ℂ)
  · by_cases e : i' = u
    · subst i'
      rw [single_mul_apply_same,h₁,mul_zero]
    exact single_mul_apply_of_ne _ _ _ _ _ e _
  symm
  by_cases e : j' = v
  · subst j'
    rw [mul_single_apply_same,h₂,zero_mul]
  exact mul_single_apply_of_ne _ _ _ _ _ e _

/-- Between different blocks of the same compact row, one of the
opposite root vectors annihilates the lowering determinant. -/
theorem lowering_opposite_off (hs : s*s = 1)
    (hm : a ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry (Q.loweringEntries k s))))
    (u v : I) (hr : UnitarySection.row p q u = UnitarySection.row p q v)
    (hne : d.coordinateBlock u ≠ d.coordinateBlock v) :
    ⁅ιₐ (C.lie.symm (single u v 1)),Q.leviToAmbient a⁆ = 0 ∨
    ⁅ιₐ (C.lie.symm (single v u 1)),Q.leviToAmbient a⁆ = 0 := by
  have h : d.coordinateBlock u ≠ k ∨ d.coordinateBlock v ≠ k :=
    or_iff_not_imp_left.mpr fun e h' ↦ hne ((not_ne_iff.mp e).trans h'.symm)
  let z (j : I) := if UnitarySection.row p q j then (-1 : ℂ) else 1
  have hz : z u = z v := by unfold z; rw [hr]
  by_cases hc : z u = s
  · have ht : z u ≠ -s := by
      rw [hc]
      intro e
      have e' : s = 0 := by linear_combination (1 / 2 : ℂ) * e
      simp [e'] at hs
    have ht' : z v ≠ -s := hz ▸ ht
    rcases h with h|h
    · exact .inl (Q.lowering_vanishes_at_single k hs hm u v (.inl h) (.inr ht'))
    exact .inr (Q.lowering_vanishes_at_single k hs hm v u (.inl h) (.inr ht))
  have hc' : z v ≠ s := hz ▸ hc
  rcases h with h|h
  · exact .inr (Q.lowering_vanishes_at_single k hs hm v u (.inr hc') (.inl h))
  exact .inl (Q.lowering_vanishes_at_single k hs hm u v (.inr hc) (.inl h))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
