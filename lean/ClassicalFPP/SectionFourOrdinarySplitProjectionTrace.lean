import ClassicalFPP.SectionFourOrdinaryFlagComparison
import ClassicalFPP.SectionFourCentralCorootCoordinates

/-! The split projection is given by the mean diagonal entry on each
ordinary Levi factor in the mixed coordinates. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "spC" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "Φ" => centralRealSplitCoordinates s hs

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification
private local instance : IsKilling ℂ spC := (symplecticComplexification (I := Fin n)).isKilling

/-- On each plane or line, the split coordinate of a real tangent is the
trace of the corresponding diagonal block divided by its dimension. -/
theorem centralOrdinarySplitProjection_mul_dim_eq_trace
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (q : Fin (n - s)) (X : spR) :
    (Fintype.card {i : Fin n // centralSplitAxis s hs i = q} : ℂ) *
        centralSignSplitProjection hs hpos mu hmu hlen hform q
          (J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] X)) =
      ∑ i : {i : Fin n // centralSplitAxis s hs i = q},
        (Φ ((1 : ℂ) ⊗ₜ[ℝ] X)).val (.inl i.val) (.inl i.val) := by
  let p := centralSplitAxisRepresentative s q
  let d := (centralSplitFunctionEquiv s hs).symm (Pi.single q (1 : ℝ))
  let H := centralOriginalRealSplitElement s hs hpos mu hmu hlen hform d
  let Y := (1 : ℂ) ⊗ₜ[ℝ] X
  let U := J.splitProjection Y
  let D : Fin n → ℂ := fun i ↦ if centralSplitAxis s hs i = q then 1 else 0
  have hD : (fun i ↦ (d.val i : ℂ)) = D := by
    funext i
    change (((Pi.single q (1 : ℝ) : Fin (n - s) → ℝ) (centralSplitAxis s hs i) : ℝ) : ℂ) = D i
    by_cases hi : centralSplitAxis s hs i = q <;> simp [D, hi]
  have hH : Φ ((G).splitInclusion H) = symplecticLevi (Matrix.diagonal D) := by
    apply Subtype.ext
    change (Φ ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val =
      symplecticLeviMatrix (Matrix.diagonal D)
    rw [centralRealSplitCoordinates_split, hD]
    simp only [symplecticLeviMatrix, Matrix.diagonal_transpose]
  have he := J.splitProjection_orthogonal Y H
  rw [← killingForm_of_equiv_apply Φ Y ((G).splitInclusion H),
    ← killingForm_of_equiv_apply Φ ((G).splitInclusion U) ((G).splitInclusion H),
    hH, killingForm_symplecticDiagonal _ _ p, killingForm_symplecticDiagonal _ _ p] at he
  have hsum := mul_left_cancel₀ (killingForm_symplecticAxisCoroot_ne_zero p) he
  have hp : centralSplitAxis s hs p = q :=
    (centralSplitAxis_eq_iff s hs q p).mpr (Or.inl rfl)
  obtain ⟨e, he⟩ := centralOrdinarySplitProjection_exists_realSplit hs hpos mu hmu hlen hform J X
  have hv (i : Fin n) (hi : centralSplitAxis s hs i = q) :
      (Φ ((G).splitInclusion U)).val (.inl i) (.inl i) =
        centralSignSplitProjection hs hpos mu hmu hlen hform q U := by
    change (Φ U.val.val).val (.inl i) (.inl i) = (Φ U.val.val).val (.inl p) (.inl p)
    change U.val.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs e at he
    rw [he, centralRealSplitCoordinates_split, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact congrArg Complex.ofReal (centralSplitFunction_eq_of_axis_eq s hs e i p (hi.trans hp.symm))
  have hfilter (f : Fin n → ℂ) :
      (∑ i, f i * D i) = ∑ i : {i : Fin n // centralSplitAxis s hs i = q}, f i.val := by
    simp only [D, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by intro i; simp) f
  rw [hfilter, hfilter] at hsum
  change _ * centralSignSplitProjection hs hpos mu hmu hlen hform q U = _
  rw [hsum]
  have ha (i : {i : Fin n // centralSplitAxis s hs i = q}) :
      (Φ ((G).splitInclusion U)).val (.inl i.val) (.inl i.val) =
        centralSignSplitProjection hs hpos mu hmu hlen hform q U := hv i.val i.property
  simp only [ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ClassicalFPP.SectionFour
