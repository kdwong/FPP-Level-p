import ClassicalFPP.SectionFourLemma47DetectedWeight
import ClassicalFPP.SectionFourLemma47Original

/-! The first-level classification for diagonal weights detected by the actual inducing coefficient. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv ClassicalFPP.RationalComodule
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
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "ρ" => originalCompactMatrixAction (n + 1)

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

/-- An ordered diagonal weight detected by an intertwiner from a
first-level constituent has precisely one of the prescribed changes. -/
theorem lemma47_original_target_detected_weight
    (A : ℤ) (k : Fin R → ℕ)
    (δ τ : CompactType A₀) (c : RationalRepresentation A₀ (symmetricMatrices I))
    (hc : ρ c = symmetricMatrixLieHom) (hocc : τ.Occurs (compactPieriTensorCoaction δ c))
    (μ ν : I → ℤ) (e₀ : Row ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ i, ν i ≤ (A : ℤ) + 1)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (β : I → ℤ) (v : V τ) (hv0 : v ≠ 0)
    (hv : ∀ i, ρ τ.action (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (hfit : (lemma47ProductWeight e β).Compatible A k) :
    (lemma47ProductWeight e β).RaisedOnce A k := by
  let weight := lemma47ProductWeight e β
  have hrow (i : I) : weight.row ((eRow).symm i) = β i :=
    (lemma47ProductWeight_row e β ((eRow).symm i)).trans (congrArg β ((eRow).apply_symm_apply i))
  have hβ : HasDiagonalWeight (V τ) (fun i ↦ weight.row ((eRow).symm i)) := by
    refine ⟨v, hv0, fun H ↦ ?_⟩
    have hv' := (lemma47_original_diagonal_units_iff τ.action β v).mpr hv H
    change ρ τ.action (H : Matrix I I ℂ) v = _
    simpa only [hrow] using hv'
  exact lemma47_original_target_product_weight δ τ c hc hocc (A : ℤ) k e₀ μ ν hμ hμdom hνdom hcap
    hδ hτ weight hfit (eRow) hβ

end ClassicalFPP.SectionFour
