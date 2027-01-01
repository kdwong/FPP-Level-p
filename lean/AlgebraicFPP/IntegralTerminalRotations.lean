import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagRowRotations

/-! Compact corrections supported on the large row. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
namespace RowRotation
open SectionSeven.Axes.RealFrame Langlands.LinearAlgebraicGroups

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)

open IntegralDatum
variable {P f} (d : Actions P f)


namespace Actions

variable (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)

include hθ hr K in
theorem sign_element (s : Fin (R.c+R.d) → ℝ) (hs : ∀ i, s i * s i = 1)
    (hd : (Matrix.diagonal (fun i ↦ - s i)).det = 1) :
    ∃ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), pointRepresentation d.small k = 1 ∧
      ∀ i, atPoint k.ofConv d.large (R.extendedBasis i) =
        (-(s i : ℂ)) • R.extendedBasis i := by
  let v : Fin (R.c+R.d) → ℝ := fun i ↦ -s i
  have h : (Matrix.diagonal v)ᵀ * Matrix.diagonal v = 1 := by
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    apply Matrix.ext
    intro i j
    by_cases e : i = j <;> simp [v,Matrix.one_apply,hs,e]
  obtain ⟨k,hk,hg⟩ := d.large_rotations hθ K hr (Equiv.refl _) _ h hd
  refine ⟨K.complexPoints k,hk,fun i ↦ ?_⟩
  have e : d.first K k (R.extendedBasis i) = -(s i : ℂ) • R.extendedBasis i := by
    simpa [Matrix.diagonal_apply,v] using hg i
  exact e

include hθ hr K in
theorem reverse_all (he : (R.c+R.d) % 2 = 0) :
    ∃ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), pointRepresentation d.small k = 1 ∧
      ∀ i, atPoint k.ofConv d.large (R.extendedBasis i) = - R.extendedBasis i := by
  obtain ⟨k,hk,he'⟩ := d.sign_element hθ K hr (fun _ ↦ 1) (by simp) (by
    rw [det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (Nat.even_iff.mpr he).neg_one_pow)
  exact ⟨k,hk,fun i ↦ by simpa using he' i⟩

include hθ hr K in
theorem reverse_except (ho : (R.c+R.d) % 2 = 1) (b₀ : Fin (R.c+R.d)) :
    ∃ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), pointRepresentation d.small k = 1 ∧
      ∀ i, atPoint k.ofConv d.large (R.extendedBasis i) =
        (-(if i = b₀ then (-1 : ℂ) else 1)) • R.extendedBasis i := by
  let s : Fin (R.c+R.d) → ℝ := fun i ↦ if i = b₀ then -1 else 1
  have hs (i) : s i * s i = 1 := by unfold s; split <;> simp
  obtain ⟨k,hk,he⟩ := d.sign_element hθ K hr s hs (by
    rw [det_diagonal]
    simp only [← neg_one_mul (s _),Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,(Nat.odd_iff.mpr ho).neg_one_pow]
    simp [s])
  exact ⟨k,hk,fun i ↦ by simpa [s,apply_ite] using he i⟩

#print axioms reverse_all
#print axioms reverse_except
end Actions
end RowRotation
end ClassicalFPP.OrdinaryGrading
