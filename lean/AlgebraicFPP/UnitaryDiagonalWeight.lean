import AlgebraicFPP.UnitaryRowWeights

/-! Strict positivity at the lower endpoint of a flat row. -/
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

theorem CompactCoefficients.row_weights (h : C.CompactCoefficients τ σ b)
    (hd : d.IsValid) (hs : Supported b (raisedRow p q r))
    (hb : C.CompactCoefficients σ τ (reverseAdjoint b G Q)) (hq : C.CompactAdjoints σ Q)
    (hx : C.HighestLine τ d.lowestWeight x)
    (hφ : G.form x = G.form x x • φ)
    (hl : ∀ T (a : (I) → ℂ), C.compactMatrixMap T = diagonal a →
      ∀ y, φ (typeLie τ T y) = (∑ i, d.lowestWeight.matrixEntry i * a i) * φ y)
    {y : Vᶜ σ} (hy : C.HighestLine σ ν y)
    (i j : I) (hi : raisedRow p q r i = true) (hj : raisedRow p q r j = false)
    (he : ∀ a : (I) → ℂ, (∑ k, ν.matrixEntry k * a k) =
      (∑ k, d.lowestWeight.matrixEntry k * a k) + (a i - a j))
    (hk : ∃ z, φ (b i j z) = 1)
    {a z : Fin d.length} (ha : d.coordinateBlock j = a) (hz : d.coordinateBlock i = z)
    (haz : a ≤ z) (flat : d.Flat a z r) (hsize : 0 < blockRowSize r (d.block a)) :
    ∃ w, RowWeights d r a z (diagonalWeight b G Q x) w := by
  refine UnitaryMatrixCoordinates.row_weights _ (diagonalWeight_nonnegative _ _ _ _) ?_ ?_ ?_
  · intro u v hu
    rw [← ha,← hz]
    exact h.support hd hs hl hy i j hi hj he u v (diagonalWeight_support hx.ne hφ hu)
  · intro u v u' v' hu hv hu' hv' eu ev
    have h₁ := d.lowest_on_equal_height u u' (raisedRow_eq (hu.trans hu'.symm))
      (by rw [blockHeight,blockHeight,eu])
    have h₂ := d.lowest_on_equal_height v v' (raisedRow_eq (hv.trans hv'.symm))
      (by rw [blockHeight,blockHeight,ev])
    exact (hb.flat_target hq hx hu hu' hv h₁).trans (hb.flat_source hq hx hv hv' hu' h₂)
  obtain ⟨u,hu,hu'⟩ := raised_axis hd a hsize
  refine ⟨u,j,hu,hj,hu',ha,?_⟩
  have hem : d.lowestWeight.matrixEntry u = d.lowestWeight.matrixEntry i := by
    rw [highest_entry d _ hu,highest_entry d _ hi,hu',hz,flat z haz le_rfl]
  rw [hb.flat_target hq hx hu hi hj hem]
  obtain ⟨t,ht⟩ := hk
  exact diagonalWeight_pos _ _ _ _ hx.ne _ _
    (adjoint_nonzero_of_highest b G Q x hx.ne hφ _ _ t (ht.trans_ne one_ne_zero))

end UnitaryMatrixCoordinates

end ClassicalFPP
