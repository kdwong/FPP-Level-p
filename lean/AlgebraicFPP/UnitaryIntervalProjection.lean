import AlgebraicFPP.UnitaryPieriProduct

/-! The compact maps and their highest coefficients for a flat interval. -/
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

theorem interval_projection (std : C.HasStandardCompactTypes) (hd : d.IsValid)
    (hp : 0 < p) (hq : 0 < q)
    (hν : ν.IsDominantIntegral) (i j : I)
    (hi : raisedRow p q r i = true) (hj : raisedRow p q r j = false)
    (hw : RowExtremal (topBracket p q) d.lowestWeight.top ν.top (single i j 1))
    (hw' : RowExtremal (bottomBracket p q) d.lowestWeight.bottom ν.bottom (single i j 1))
    {a z : Fin d.length} (ha : d.coordinateBlock j = a) (hz : d.coordinateBlock i = z)
    (haz : a ≤ z) (flat : d.Flat a z r) (hsize : 0 < blockRowSize r (d.block a))
    (H : K) (hH : C.compactMatrixMap H = heightMatrix d) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    let σ := F.compactType ν hν
    let t := ∑ k, d.lowestWeight.matrixEntry k * (blockHeight d k : ℂ)
    ∀ x, C.HighestLine τ d.lowestWeight x →
      ∀ φ, HighestGrade.IsDual (typeLie τ H) t x φ →
      ∀ G : PositiveForm (Vᶜ τ), C.CompactAdjoints τ G →
      ∃ b, C.CompactCoefficients τ σ b ∧ Supported b (raisedRow p q r) ∧
        ∃ Q : PositiveForm (Vᶜ σ), C.CompactCoefficients σ τ (reverseAdjoint b G Q) ∧
        ∃ w : Fin d.length → Fin d.length → ℝ,
          (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j ≠ 0 → a ≤ i ∧ j ≤ z) ∧ 0 < w a a ∧
          ∀ u v l m, φ (b l m (reverseAdjoint b G Q v u x)) =
            if u = l ∧ v = m then
              if raisedRow p q r u = true ∧ raisedRow p q r v = false then
                (w (d.coordinateBlock v) (d.coordinateBlock u) : ℂ) else 0
            else 0 := by
  intro τ σ t x hx φ hφ G hg
  have hx' := hx.height hd H hH
  obtain ⟨b,hb,hs,hij,hinj⟩ := C.pieri_coefficients std hp hq hd.2.2.2.2.2.2 hν
    i j hi hj hw hw' H hH x hx' φ hφ
  let Q := pulled b G hinj
  have hc : C.CompactCoefficients σ τ (reverseAdjoint b G Q) := hb.reverse hg hinj
  have hq' : C.CompactAdjoints σ Q := hb.adjoint hg hinj
  have hf := G.highest_dual x hx.ne (hg.diagonal H (blockHeight d) hH) hx' hφ
  have hl := weight_dual hH hx' hφ hx.diagonal
  obtain ⟨y,hy⟩ := highest_line std hν
  obtain ⟨w,h⟩ := hb.row_weights hd hs hc hq' hx hf hl hy i j hi hj
    (extremal_difference i j hw hw') hij ha hz haz flat hsize
  exact ⟨b,hb,hs,Q,hc,w,h.nonneg,h.support,h.positive,hb.projection hc hs hx hf hl h⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
