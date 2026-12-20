import ClassicalFPP.SectionFourCoarseContentParabolic
import ClassicalFPP.SectionFourOriginalLeviCompactRho

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct BigOperators

set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ) (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalAdaptedGradingParabolic n μ hμ c hc hadapt))
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

local notation "W" => Module.Dual ℂ (originalNativeCompactCartan n)
local notation "𝔱" => originalNativeCompactCartan n
local notation "ψ" => originalNativeCompactWeightCoordinates n

/-- The native coordinate of twice the compact Levi half-sum. A compact
root contributes precisely when its two axes have equal grading. -/
def compactLeviRhoRow {m : ℕ} (d : Fin m → ℝ) (i : Fin m) : ℂ :=
  ∑ j, ((if i < j ∧ d i = d j then 1 else 0) - (if j < i ∧ d j = d i then 1 else 0))

theorem compactLeviRhoRow_ordered_factor {m p q : ℕ} (d : Fin m → ℝ)
    (a : Fin m ≃ Fin p ⊕ Fin q)
    (hmono : StrictMono (fun i : Fin p ↦ a.symm (.inl i)))
    (hsep : ∀ (i : Fin p) (j : Fin q), d (a.symm (.inl i)) ≠ d (a.symm (.inr j))) (i : Fin p) :
    compactLeviRhoRow d (a.symm (.inl i)) = compactLeviRhoRow (d ∘ a.symm ∘ Sum.inl) i := by
  let f (j : Fin m) : ℂ :=
    (if a.symm (.inl i) < j ∧ d (a.symm (.inl i)) = d j then 1 else 0) -
      (if j < a.symm (.inl i) ∧ d j = d (a.symm (.inl i)) then 1 else 0)
  change (∑ j, f j) = _
  rw [← a.symm.sum_comp f, Fintype.sum_sum_type]
  have hsep' (j : Fin q) := (hsep i j).symm
  simp [f, compactLeviRhoRow, hmono.lt_iff_lt, hsep, hsep']

/-- The squared norm of a compact highest weight after addition of
twice the compact Levi half-sum, in native coordinates. -/
def compactLeviShiftedNorm {m : ℕ} (d : Fin m → ℝ) (ζ : Fin m → ℂ) : ℝ :=
  ∑ i, (star (ζ i + compactLeviRhoRow d i) * (ζ i + compactLeviRhoRow d i)).re

theorem compactLeviShiftedNorm_ordered_product {m p q : ℕ} (d : Fin m → ℝ)
    (a : Fin m ≃ Fin p ⊕ Fin q)
    (hl : StrictMono (fun i : Fin p ↦ a.symm (.inl i)))
    (hr : StrictMono (fun j : Fin q ↦ a.symm (.inr j)))
    (hsep : ∀ (i : Fin p) (j : Fin q), d (a.symm (.inl i)) ≠ d (a.symm (.inr j)))
    (ζ : Fin m → ℂ) :
    compactLeviShiftedNorm d ζ =
      compactLeviShiftedNorm (d ∘ a.symm ∘ Sum.inl) (ζ ∘ a.symm ∘ Sum.inl) +
      compactLeviShiftedNorm (d ∘ a.symm ∘ Sum.inr) (ζ ∘ a.symm ∘ Sum.inr) := by
  let b := a.trans (Equiv.sumComm _ _)
  have hrho (j : Fin q) : compactLeviRhoRow d (a.symm (.inr j)) =
      compactLeviRhoRow (d ∘ a.symm ∘ Sum.inr) j :=
    compactLeviRhoRow_ordered_factor d b hr (fun j i ↦ (hsep i j).symm) j
  unfold compactLeviShiftedNorm
  rw [← a.symm.sum_comp (fun i ↦ (star (ζ i + compactLeviRhoRow d i) *
    (ζ i + compactLeviRhoRow d i)).re), Fintype.sum_sum_type]
  simp only [compactLeviRhoRow_ordered_factor d a hl hsep, hrho, Function.comp_apply]

/-- The grading in every Cartan supplied for the original content
parabolic is the actual original signed-content Cartan element. -/
theorem originalAdaptedCartan_compactGrading_eq :
    C.compactGrading = originalNativeCompactCartanParameter n c := by
  apply Subtype.ext
  apply Subtype.ext
  have he := congrArg (fun T : (Q).C.h ↦ (T : ℂ ⊗[ℝ]
    LieAlgebra.Symplectic.sp (Fin n) ℝ)) C.grading_eq
  rw [C.include_eq] at he
  exact he

theorem originalAdaptedCartan_leviRhoCompact_coordinates (i : Fin n) :
    ψ ((2 : ℕ) • C.leviRhoCompact) i = compactLeviRhoRow c i := by
  have hhalf (w : W) : (2 : ℕ) • ((1 / 2 : ℂ) • w) = w := by module
  change ψ ((2 : ℕ) • ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : (𝔱).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re ∧
      α.1 C.compactGrading = 0), α.1.toLinear)) i = _
  rw [hhalf, originalAdaptedCartan_compactGrading_eq]
  simp only [map_sum, Finset.sum_apply, compact_levi_root_coordinate_sum]
  let f (u v : Fin n) : ℂ := if u < v ∧ c u = c v then 1 else 0
  have hterm (u v : Fin n) :
      (if u < v ∧ c u = c v then
        ((if u = i then 1 else 0) - (if v = i then 1 else 0) : ℂ) else 0) =
      (if u = i then f u v else 0) - (if v = i then f u v else 0) := by
    by_cases h : u < v ∧ c u = c v
    · simp only [f, if_pos h]
    · simp only [f, if_neg h, ite_self, sub_zero]
  have hswap : (∑ u : Fin n, ∑ v : Fin n, if v = i then f u v else 0) =
      ∑ v : Fin n, ∑ u : Fin n, if v = i then f u v else 0 := Finset.sum_comm
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hswap]
  simp [compactLeviRhoRow, f, Finset.sum_sub_distrib]

theorem originalAdaptedCartan_compactLeviShiftedNorm (ζ : C.Weight) :
    (D).weightForm (ζ + (2 : ℕ) • C.leviRhoCompact) (ζ + (2 : ℕ) • C.leviRhoCompact) =
      compactLeviShiftedNorm c (ψ ζ) := by
  let ρ : W := C.leviRhoCompact
  let weight : W := ζ
  have hrow (i : Fin n) : ψ ((2 : ℕ) • ρ) i = compactLeviRhoRow c i :=
    originalAdaptedCartan_leviRhoCompact_coordinates n μ hμ c hc hadapt C i
  change originalNativeCompactWeightForm n (weight + (2 : ℕ) • ρ) (weight + (2 : ℕ) • ρ) =
    compactLeviShiftedNorm c (ψ weight)
  rw [originalNativeCompactWeightForm_apply]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, map_add, Pi.add_apply,
    hrow, compactLeviShiftedNorm]

/-- Twice the actual compact Levi half-sum has the standard type-A
coordinates on each increasingly enumerated original content fibre. -/
theorem originalAdaptedCartan_leviRhoCompact_level_coordinates
    (a : ℝ) (t : Fin (contentLevelIndexSet c a).card) :
    ψ ((2 : ℕ) • C.leviRhoCompact) (contentLevelIndex c a t) =
      ((contentLevelIndexSet c a).card : ℂ) - 1 - 2 * t.val := by
  have hhalf (w : W) : (2 : ℕ) • ((1 / 2 : ℂ) • w) = w := by module
  change ψ ((2 : ℕ) • ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : (𝔱).root ↦ 0 < (α.1 (originalNativeCompactPositiveElement n)).re ∧
      α.1 C.compactGrading = 0), α.1.toLinear)) _ = _
  rw [hhalf, originalAdaptedCartan_compactGrading_eq]
  simpa only [map_sum, Finset.sum_apply] using
    originalNativeCompact_leviRootSum_level_coordinates n c a t

/-- On decreasingly enumerated negative axes the native compact Levi
half-sum is the negative of the local bottom-row half-sum. -/
theorem originalAdaptedCartan_leviRhoCompact_negative_coordinates
    (a : ℝ) (t : Fin (contentLevelIndexSet c (-a)).card) :
    ψ ((2 : ℕ) • C.leviRhoCompact) (contentNegativeLevelIndex c a t) =
      -(((contentLevelIndexSet c (-a)).card : ℂ) - 1 - 2 * t.val) := by
  have he := originalAdaptedCartan_leviRhoCompact_level_coordinates n μ hμ c hc hadapt C (-a) t.rev
  change ψ ((2 : ℕ) • C.leviRhoCompact) (contentLevelIndex c (-a) t.rev) = _
  rw [he]
  have hr : t.rev.val + t.val + 1 = (contentLevelIndexSet c (-a)).card := by
    simp only [Fin.val_rev]
    omega
  have hrC : (t.rev.val : ℂ) + (t.val : ℂ) + 1 =
      ((contentLevelIndexSet c (-a)).card : ℂ) := by exact_mod_cast hr
  linear_combination -2 * hrC

end ClassicalFPP.SectionFour
