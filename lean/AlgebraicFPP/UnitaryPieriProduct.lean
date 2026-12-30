import AlgebraicFPP.UnitaryDiagonalWeight
import AlgebraicFPP.UnitaryPieriCoefficients

/-! The projection coefficient on the compact highest line, with all matrix indices specified. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}
variable {μ ν : UnitaryWeight p q} {φ : Module.Dual ℂ (Fin τ.dim → ℂ)}
  {x : Fin τ.dim → ℂ} {G : PositiveForm (Fin τ.dim → ℂ)} {Q : PositiveForm (Fin σ.dim → ℂ)}
open UnitaryRows

theorem CompactCoefficients.projection (h : C.CompactCoefficients τ σ b)
    (hb : C.CompactCoefficients σ τ (reverseAdjoint b G Q))
    (hs : Supported b (raisedRow p q r))
    (hx : C.HighestLine τ μ x) (hφ : G.form x = G.form x x • φ)
    (hl : ∀ T (a : (I) → ℂ), C.compactMatrixMap T = diagonal a →
      ∀ y, φ (typeLie τ T y) = (∑ i, μ.matrixEntry i * a i) * φ y)
    {a z : Fin d.length} {w : Fin d.length → Fin d.length → ℝ}
    (hw : RowWeights d r a z (diagonalWeight b G Q x) w)
    (u v l m : I) :
    φ (b l m (reverseAdjoint b G Q v u x)) =
      if u = l ∧ v = m then
        if raisedRow p q r u = true ∧ raisedRow p q r v = false then
          (w (d.coordinateBlock v) (d.coordinateBlock u) : ℂ) else 0
      else 0 := by
  have he (i : I) : ∃ M₁ : Module.End ℂ (Vᶜ τ), ∃ N : Module.End ℂ (Vᶜ σ), ∃ t : ℂ,
      Coefficient b M₁ N i i ∧ Coefficient (reverseAdjoint b G Q) N M₁ i i ∧
        M₁ x = t • x ∧ ∀ y, φ (M₁ y) = t * φ y := by
    obtain ⟨D,hD⟩ := C.compact_unit i i rfl
    have hD' : C.compactMatrixMap D = diagonal (Pi.single i 1) := by rw [diagonal_single,hD]
    exact ⟨_,_,_,h D i i hD,hb D i i hD,hx.diagonal D _ hD',hl D _ hD'⟩
  unfold reverseAdjoint
  rw [coefficient_diagonal G Q hx.ne hφ he hs.diagonal]
  by_cases e : raisedRow p q r u = true ∧ raisedRow p q r v = false
  · rw [if_pos e,hw.entry u v e.1 e.2]
  have hz : diagonalWeight b G Q x u v = 0 :=
    Classical.byContradiction fun h ↦ e (diagonalWeight_corner hs h)
  rw [if_neg e,hz,Complex.ofReal_zero]

end UnitaryMatrixCoordinates

end ClassicalFPP
