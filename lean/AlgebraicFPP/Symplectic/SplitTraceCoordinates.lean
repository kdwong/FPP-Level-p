import AlgebraicFPP.Symplectic.TraceCoordinates
import AlgebraicFPP.Symplectic.SplitLeviConjugation
import ClassicalFPP.SectionFourTrivialRelativeCompactSpan
import ClassicalFPP.SectionFourTrivialModularTrace

/-! The divergence of the compact vector fields in relative split induction. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Matrix
open scoped TensorProduct Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour
open CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (x y : Fin n → ℝ)

local notation "Ax" => Fin n ⊕ Fin n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "sp" => LieAlgebra.Symplectic.sp (Fin n) ℂ
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin n)
local notation "p" => lemma47OriginalSplitParabolicLie n x
local notation "l" => lemma47OriginalSplitLeviLie n y
local notation "L" => lemma47SplitLeviPair y
local notation "F" => symplecticComplexification (I := Fin n)
local notation "Γ" => splitLeviPairConjugation y
local notation "q" => (p).comap (l).incl
local notation "K" => (L).inclusion.range
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ

/-- The relative parabolic is defined over the real form of the
coarser Levi. Indeed, its matrix equations only prescribe zeros. -/
theorem relativeSplitParabolic_conjugate (X : l) (hX : X ∈ q) : (Γ).lie X ∈ q := by
  change F X.val ∈ lemma47SplitParabolicMatrixLie (S := ℂ) x at hX
  change F (complexificationConjugation spR X.val) ∈
    lemma47SplitParabolicMatrixLie (S := ℂ) x
  intro i j hij
  change (F (complexificationConjugation spR X.val)).val i j = 0
  rw [symplecticComplexification_conjugation n, Matrix.map_apply, hX hij, map_zero]

/-- The defining representation of the compact tangent subalgebra. -/
def relativeCompactMatrix : (K) →ₗ[ℂ] Matrix (Ax) (Ax) ℂ where
  toFun X := (F X.val.val).val
  map_add' X Y := congrArg Subtype.val (map_add (F) X.val.val Y.val.val)
  map_smul' a X := congrArg Subtype.val (map_smul (F) a X.val.val)

theorem relativeCompactMatrix_skew (X : K) :
    -(relativeCompactMatrix y X).transpose = relativeCompactMatrix y X := by
  apply (compactDefiningSymplecticLieHom_mem_range_iff n (F X.val.val)).mp
  obtain ⟨D, hD⟩ := X.property
  let E := coordinateTangentMap (lemma47SplitCompactComplexRestriction y) D
  refine ⟨E, ?_⟩
  have h : (F).symm (compactDefiningSymplecticLieHom n E) = X.val.val :=
    congrArg (fun Z : l ↦ Z.val) hD
  exact (F).symm_apply_eq.mp h

/-- Conjugate transpose on the compact tangent algebra is the negative
of its real-form conjugation. This preserves its intersection with the
relative parabolic. -/
theorem relativeCompactMatrix_star (X : K) :
    ∃ Y : K, relativeCompactMatrix y Y = (relativeCompactMatrix y X)ᴴ ∧
      (X.val ∈ q → Y.val ∈ q) := by
  have hc : (Γ).lie X.val ∈ K := by
    obtain ⟨D, hD⟩ := X.property
    exact ⟨(Γ).coordinate.tangent D, ((Γ).inclusion D).symm.trans (congrArg (Γ).lie hD)⟩
  refine ⟨⟨-(Γ).lie X.val, (K).neg_mem hc⟩, ?_,
    fun h ↦ (q).neg_mem (relativeSplitParabolic_conjugate x y _ h)⟩
  change (F (-(complexificationConjugation spR X.val.val))).val =
    (relativeCompactMatrix y X)ᴴ
  rw [map_neg]
  ext i j
  have he := congrArg (fun M : Matrix (Ax) (Ax) ℂ ↦ M i j) (relativeCompactMatrix_skew y X)
  change -(relativeCompactMatrix y X) j i = (relativeCompactMatrix y X) i j at he
  change -(F (complexificationConjugation spR X.val.val)).val i j = _
  rw [symplecticComplexification_conjugation n, Matrix.map_apply, Matrix.conjTranspose_apply]
  change -star (relativeCompactMatrix y X i j) = star (relativeCompactMatrix y X j i)
  rw [← he, star_neg, neg_neg]

private theorem relativeCompactMatrix_lie (X Y : K) :
    relativeCompactMatrix y ⁅X,Y⁆ = relativeCompactMatrix y X * relativeCompactMatrix y Y -
      relativeCompactMatrix y Y * relativeCompactMatrix y X :=
  congrArg Subtype.val (LieEquiv.map_lie (F) X.val.val Y.val.val)

/-- The trace coordinates for the parabolic of the fine flag inside
the Levi algebra of the coarse flag. -/
theorem relativeSplit_traceCoordinates :
    Nonempty (TraceCoordinates (L) (q)) := by
  refine traceCoordinates_of_matrix (L) (q) (lemma47Split_relative_compact_span x y)
    (lemma47SplitLevi_trace_ad y) (relativeCompactMatrix y) ?_
    (relativeCompactMatrix_lie y) (relativeCompactMatrix_star x y)
  intro X Y h
  exact Subtype.ext (Subtype.ext ((F).injective (Subtype.ext h)))

end ClassicalFPP.SectionFour
