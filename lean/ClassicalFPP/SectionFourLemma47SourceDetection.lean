import ClassicalFPP.SectionFourLemma47DetectedWeight
import ClassicalFPP.SectionFourLemma47Original
import ClassicalFPP.SectionFourLemma47ReflectionWeight

/-! Detection of the extremal compact line in every nonzero map from the enlarged lowest type. -/

noncomputable section

open Matrix LieAlgebra LieModule WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "Aℂ" => ℂ ⊗[ℝ] A₀
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "ρ" => originalCompactMatrixAction (n + 1)
local notation "dwt" β => matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ))

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (δ : CompactType A₀) : LieRingModule (Matrix I I ℂ) (V δ) :=
  LieRingModule.compLieHom (V δ) (ρ δ.action)
private local instance (δ : CompactType A₀) : LieModule ℂ (Matrix I I ℂ) (V δ) :=
  LieModule.compLieHom (V δ) (ρ δ.action)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I₀ e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "eRow" => ((lemma47ProductAxes (R := R) (j := j) (b := b) (m := m)).trans e)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n + 1) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "framePoint" => (lemma47NativePointOfMatrix (n + 1)
  (lemma47CompactIsotropicFrame (n := n + 1) (m := m) (R := R) (j := j) (b := b) e))

include e d hd he in
/-- Every nonzero compact intertwiner from the enlarged lowest type
is nonzero on its extremal line in the isotropic frame. -/
theorem lemma47_original_hom_detects_extremal
    (A : ℤ) (k : Fin R → ℕ) {U : Type} [AddCommGroup U] [Module ℂ U]
    (Z : TauCeti.Comodule ℂ B U)
    (δ : CompactType A₀) (μ : I → ℤ) (e₀ : Row ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (f : (V δ) →ₗ[ℂ] U) (hf : f ≠ 0)
    (hmap : ∀ (p : B →ₐ[ℂ] ℂ) (x : V δ), f (atPoint (p.comp (r).toAlgHom) δ.action x) =
      atPoint p Z (f x))
    (hcompatible : ∀ (β : I → ℤ) (x : V δ),
      (∀ i, ρ δ.action (Matrix.single i i (1 : ℂ)) x = (β i : ℂ) • x) →
      f (atPoint (framePoint).ofConv δ.action x) ≠ 0 →
      (∀ i, (lemma47ProductWeight e β).lower i ≤ (lemma47ProductWeight e β).upper i) →
      (lemma47ProductWeight e β).Compatible A k)
    (v₀ : V δ) (hv₀ : v₀ ≠ 0)
    (h₀ : ∀ H : matrixDiagonalLie (n + 1), ρ δ.action (H : Matrix I I ℂ) v₀ =
      (dwt (fun i ↦ (EnlargedCompactWeight.original A k).row ((eRow).symm i))) H • v₀) :
    f (atPoint (framePoint).ofConv δ.action v₀) ≠ 0 := by
  let a : WithConv (Aℂ →ₐ[ℂ] ℂ) := framePoint
  let J := f.comp (atPoint a.ofConv δ.action)
  have hJ : J ≠ 0 := by
    intro h
    apply hf
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun h (atPoint (a⁻¹).ofConv δ.action x)
    have ha : a * a⁻¹ = 1 := mul_inv_cancel a
    change f (atPoint a.ofConv δ.action (atPoint (a⁻¹).ofConv δ.action x)) = 0 at hx
    rw [← atPoint_convMul, ha, atPoint_convOne] at hx
    exact hx
  obtain ⟨β, v, hv, hvdiag⟩ := lemma47_original_map_detects_diagonal_weight δ μ hδ J hJ
  have hvunits := (lemma47_original_diagonal_units_iff δ.action β v).mp hvdiag
  obtain ⟨γ, u, huaxis, hu, hordered⟩ := lemma47Reflect_detected_weight e d hd he δ.action Z
    β v hvunits f hmap hv
  let rowWeight := lemma47ProductWeight e γ
  have hfit := hcompatible γ u huaxis hu hordered
  have hu0 : u ≠ 0 := by
    intro h
    exact hu (by rw [h, map_zero, map_zero])
  have hrow (i : I) : rowWeight.row ((eRow).symm i) = γ i := by
    rw [lemma47ProductWeight_row, Equiv.apply_symm_apply]
  have hγ : HasDiagonalWeight (V δ) (fun i ↦ rowWeight.row ((eRow).symm i)) := by
    refine ⟨u, hu0, fun H ↦ ?_⟩
    have hu' := (lemma47_original_diagonal_units_iff δ.action γ u).mpr huaxis H
    change ρ δ.action (H : Matrix I I ℂ) u = _
    simpa only [hrow] using hu'
  obtain ⟨hcase, hdim⟩ := lemma47_original_source_product_weight δ (A : ℤ) k e₀ (eRow) μ hμ hδ
  have hw := hcase rowWeight hfit hγ
  let L := weightSpace (V δ) ((dwt (fun i ↦ (EnlargedCompactWeight.original (A : ℤ) k).row
    ((eRow).symm i))) : matrixDiagonalLie (n + 1) → ℂ)
  have h₀mem : v₀ ∈ L := (mem_weightSpace _ v₀).mpr h₀
  have hUm : u ∈ L := by
    apply (mem_weightSpace _ u).mpr
    intro H
    have hweight : γ = fun i ↦ (EnlargedCompactWeight.original (A : ℤ) k).row ((eRow).symm i) := by
      funext i
      exact (hrow i).symm.trans (congrArg (fun x : EnlargedCompactWeight R j b m ↦ x.row ((eRow).symm i)) hw)
    exact hweight ▸ (lemma47_original_diagonal_units_iff δ.action γ u).mpr huaxis H
  let x : L := ⟨v₀, h₀mem⟩
  have hx : x ≠ 0 := fun h ↦ hv₀ (congrArg Subtype.val h)
  obtain ⟨a₀, ha₀⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hdim ⟨u, hUm⟩
  have hU : u = a₀ • v₀ := congrArg Subtype.val ha₀.symm
  intro hzero
  exact hu (by rw [hU, map_smul, map_smul, hzero, smul_zero])

end ClassicalFPP.SectionFour
