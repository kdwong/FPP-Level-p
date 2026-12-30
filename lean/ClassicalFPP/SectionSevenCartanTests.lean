import ClassicalFPP.SectionSevenDerivedPositive
import ClassicalFPP.SectionSevenRootPowers

/-! Raising relations tested on arbitrary elements of the compact Cartan.
This permits a second coordinate at a short root on an integral wall. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2850
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)

local notation "K" => P.k
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "pos" => positiveRootSubalgebra D.h D.positiveElement

private local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical
local notation "S" => derivedSeries ℂ K 1
local notation "b" => D.h.comap (S).incl
local notation "inclD" => PositiveCartan.derivedCartanIncl D.h
private local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
private local instance : IsKilling ℂ S := isKilling_derivedSeries

theorem string_eigenvalue_at {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {W : Type} [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    {H X : L} {w : W} {a t : ℂ} (hr : ⁅H,X⁆ = a • X) (hw : ⁅H,w⁆ = t • w) (k : ℕ) :
    ⁅H, (LieModule.toEnd ℂ L W X ^ k) w⁆ =
      (t + k * a) • (LieModule.toEnd ℂ L W X ^ k) w := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply, leibniz_lie, hr,
      smul_lie, ih, lie_smul, ← add_smul, Nat.cast_succ]
    congr 1
    ring

theorem derived_root_action (α : D.h.root) (β : (b).root)
    (he : ∀ y : b, β.1 y = α.1 (inclD y)) {X : S}
    (hX : X ∈ rootSpace (b) (β.1 : b → ℂ)) (Y : D.h) :
    ⁅(Y : K), (X : K)⁆ = α.1 Y • (X : K) := by
  have hx : (X : K) ∈ weightSpace (K) (α.1 : D.h → ℂ) := by
    apply (mem_weightSpace_comap_ideal_iff D.h (S) center_sup_derived_toSubmodule
      (α.1 : Module.Dual ℂ D.h) (root_apply_center_eq_zero D.h α) X).mp
    apply (mem_weightSpace (M := S) _ _).mpr
    intro y
    change ⁅(y : S), X⁆ = α.1 (inclD y) • X
    rw [← he]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hX y
  exact (mem_weightSpace _ _).mp hx Y

variable {E : Type} [AddCommGroup E] [Module ℂ E] [LieRingModule P.k E] [LieModule ℂ P.k E]

/-- At each root, a Cartan element separates the proposed weight of the
first forbidden power from all weights of the second factor. -/
def CartanTests (χ ν : Module.Dual ℂ D.h) (E : Type) [AddCommGroup E] [Module ℂ E]
    [LieRingModule P.k E] [LieModule ℂ P.k E] : Prop :=
  ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
    ∀ m : ℕ, χ (D.coroot α) = (m : ℂ) → ∃ Y : D.h,
      ∀ (t : ℂ) (w : E), w ≠ 0 → ⁅(Y : K),w⁆ = t • w →
        t.re < (ν Y + ((m:ℂ)+1) * α.1 Y).re

theorem cartanTests_of_bounds {χ ν : Module.Dual ℂ D.h}
    (bounds : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      0 ≤ ((χ + ν) (D.coroot α)).re ∧
      ∀ (t : ℂ) (w : E), w ≠ 0 → ⁅(D.coroot α : K),w⁆ = t • w →
        t.re < (χ (D.coroot α)).re + 2) : CartanTests D χ ν E := by
  intro α ha m hm
  obtain ⟨h₁,h₂⟩ := bounds α ha
  refine ⟨D.coroot α,fun t w hw he ↦ ?_⟩
  have h := h₂ _ _ hw he
  rw [D.coroot_normalized]
  norm_num [hm,Complex.mul_re] at h₁ h ⊢
  linarith

theorem root_power_of_tests {χ ν : Module.Dual ℂ D.h} {u : E}
    (hw : ∀ Y : D.h, ⁅(Y : K),u⁆ = ν Y • u)
    (tests : CartanTests D χ ν E)
    (α : D.h.root) (ha : 0 < (α.1 D.positiveElement).re)
    (β : (b).root) (he : ∀ y : b, β.1 y = α.1 (inclD y))
    (m : ℕ) (hm : χ (inclD (IsKilling.coroot β.1)) = (m : ℂ)) (X : S)
    (hX : X ∈ rootSpace (b) (β.1 : b → ℂ)) :
    (LieModule.toEnd ℂ (S) E X ^ (m+1)) u = 0 := by
  obtain ⟨Y,hY⟩ := tests α ha m (by rw [D.coroot_eq_derivedCoroot α β he]; exact hm)
  have h := string_eigenvalue_at (derived_root_action D α β he hX Y) (hw Y) (m+1)
  by_contra hne
  have hg := hY _ _ hne h
  rw [Nat.cast_succ] at hg
  exact lt_irrefl _ hg

end ClassicalFPP.SectionSeven
