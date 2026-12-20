import ClassicalFPP.ExternalOrdinaryInduction
import ClassicalFPP.SectionFourScalarPairCharacter

/-! The ordinary half-density from the adjoint trace of a real parabolic. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]

/-- A rationally invariant differential that vanishes on the compact
Lie algebra defines a character with trivial compact value. -/
def trivialCompactScale (P : AlgebraicPair B g) (χ : PairCharacter P)
    (hzero : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
      χ.differential (P.inclusion D) = 0) (z : ℂ) : PairCharacter P where
  value := 1
  differential :=
    { toLinearMap := z • χ.differential.toLinearMap
      map_lie' := by
        intro x y
        change z * χ.differential ⁅x, y⁆ = _
        rw [χ.differential.map_lie]
        simp only [Ring.lie_def]
        ring }
  adjoint := by
    intro x
    change (z • χ.differential.toLinearMap).rTensor B (P.adjoint.coact x) =
      (z * χ.differential x) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, χ.adjoint]
    exact TensorProduct.smul_tmul' _ _ _
  tangent := by
    intro D
    have h1 : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    change z * χ.differential (P.inclusion D) = tangentFunctional B D 1
    rw [hzero D, mul_zero, h1]

variable {A l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing l] [LieAlgebra ℂ l]

/-- The ordinary half-density is the half adjoint trace on the actual
radical, provided that trace vanishes on the compact tangent algebra. -/
def normalizedDataOfTraceZero {P : AlgebraicPair A g} {L : AlgebraicPair B l}
    (N : RelativeNormalizedInductionData P L)
    (htrace : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
      LinearMap.trace ℂ N.radical.V
        (N.radical.action (N.parabolicPair.inclusion D)) = 0) :
    NormalizedData P L := by
  let χ := N.determinant
  have hdet (x : N.parabolic) : χ.differential x =
      LinearMap.trace ℂ N.radical.V (N.radical.action x) := by
    simp only [χ, RelativeNormalizedInductionData.determinant,
      pairDeterminantCharacter, LinearMap.smul_apply, LinearMap.comp_apply,
      Nat.cast_one, one_smul]
    rfl
  have hzero : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
      χ.differential (N.parabolicPair.inclusion D) = 0 := by
    intro D
    rw [hdet]
    exact htrace D
  let density := trivialCompactScale N.parabolicPair χ hzero (1 / 2 : ℂ)
  refine
    { parabolicData := N
      halfDensity := density
      compact_trivial := rfl
      halfTrace := ?_ }
  intro x
  change (1 / 2 : ℂ) * χ.differential x = _
  rw [hdet]

/-- If the algebraic inducing pair has zero Lie algebra, the radical
appearing in the normalized datum identifies with the whole parabolic.
Its half-density is therefore half the adjoint trace on the parabolic. -/
theorem NormalizedData.halfTrace_eq_adjoint_of_projection_zero
    {P : AlgebraicPair A g} {L : AlgebraicPair B l} (N : NormalizedData P L)
    (hzero : N.parabolicData.projection = 0) (X : N.parabolicData.parabolic) :
    N.halfDensity.differential X = (1 / 2 : ℂ) *
      LinearMap.trace ℂ N.parabolicData.parabolic (LieAlgebra.ad ℂ N.parabolicData.parabolic X) := by
  let D := N.parabolicData
  letI := D.radical_finite
  have hr : LinearMap.range D.radicalEmbedding = D.parabolic.toSubmodule := by
    rw [D.radical_range]
    change (N.parabolicData.projection.toLinearMap.ker).map D.parabolic.incl.toLinearMap = _
    rw [hzero]
    change (0 : D.parabolic →ₗ[ℂ] l).ker.map D.parabolic.incl.toLinearMap = _
    rw [LinearMap.ker_zero, Submodule.map_top]
    exact Submodule.range_subtype D.parabolic.toSubmodule
  let j : D.radical.V →ₗ[ℂ] D.parabolic := D.radicalEmbedding.codRestrict _ (fun v ↦
    hr ▸ (show D.radicalEmbedding v ∈ LinearMap.range D.radicalEmbedding from ⟨v, rfl⟩))
  let E := LinearEquiv.ofBijective j ⟨fun a b h ↦ D.radical_injective (congrArg Subtype.val h),
    fun Y ↦ by
      obtain ⟨v, hv⟩ := show Y.val ∈ LinearMap.range D.radicalEmbedding by rw [hr]; exact Y.property
      exact ⟨v, Subtype.ext hv⟩⟩
  have he : E.conj (D.radical.action X) = LieAlgebra.ad ℂ D.parabolic X := by
    apply LinearMap.ext
    intro Y
    obtain ⟨v, rfl⟩ := E.surjective Y
    rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
    exact Subtype.ext (D.radical_action X v)
  rw [N.halfTrace, ← he, LinearMap.trace_conj']

/-- The adjoint trace of the radical vanishes on the derived Lie algebra
of every relative parabolic. -/
theorem radicalTrace_zero_of_mem_derived
    {P : AlgebraicPair A g} {L : AlgebraicPair B l}
    (N : RelativeNormalizedInductionData P L) (x : N.parabolic)
    (hx : x ∈ LieAlgebra.derivedSeries ℂ N.parabolic 1) :
    LinearMap.trace ℂ N.radical.V (N.radical.action x) = 0 := by
  let t : N.parabolic →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ N.radical.V).comp N.radical.action.toLinearMap
  have ht (a b : N.parabolic) : t ⁅a, b⁆ = 0 := by
    change LinearMap.trace ℂ N.radical.V (N.radical.action ⁅a, b⁆) = 0
    rw [N.radical.action.map_lie, LinearMap.trace_lie]
  have hx' : x ∈ Submodule.span ℂ
      {y : N.parabolic | ∃ a b : N.parabolic, ⁅a, b⁆ = y} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]
    exact hx
  clear hx
  have hz : t x = 0 := by
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, rfl⟩ := hy
      exact ht a b
    | zero => exact map_zero t
    | add y z _ _ hy hz => simpa only [map_add, hy, hz, add_zero]
    | smul c y _ hy => simpa only [map_smul, hy, smul_zero]
  exact hz

end ClassicalFPP.OrdinaryInduction
