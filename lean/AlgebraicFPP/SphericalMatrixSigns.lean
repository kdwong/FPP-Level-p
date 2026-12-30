import AlgebraicFPP.SphericalBlockSigns
import AlgebraicFPP.SphericalMatrixAdjoint
import ClassicalFPP.SphericalActiveScalarDiagonal
import ClassicalFPP.RealPointHermitianAlgebraic
import AlgebraicFPP.CompactRealization

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

open RationalComodule SectionTen WithConv
local notation "σ₀" => Equiv.refl (Fin (n+1))
open CompactMultiplicity
open scoped ComplexConjugate
variable [FiniteDimensional ℂ l] {J : HC.{0} R.pair} (Γ : PairConjugation P)
open SectionFour SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

open ActiveBlock CompactInduction
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

/-- The two signs are detected by the diagonal projections in the matrix
realization of the Lie algebra. The compact group need only act by the adjoint
representation on these matrices. -/
theorem spherical_matrix_signs
    (K : CompactRealization A) (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (L : l ≃ₗ⁅ℂ⁆ (Full))
    {M : Subgroup R.K} (V : S → GK.{0} R.pair)
    (F : ∀ σ, CompactInduction R M (V σ))
    (Y : (Fin τ.dim → ℂ) →ₗ[ℂ] l)
    (hY : ∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w))
    (hy : ∀ w, Matrix.trace (L (Y w)) = 0)
    (hdiag : ∀ v : Diagonal n, ∃ w, L (Y w) = scalarBlocks T (fun j ↦ (v.val j : ℂ)))
    (hm : ∀ m ∈ M, ∀ j, matrixAdjoint R L m (axis T j) = axis T j)
    (hn : ∀ x y : I, ∃ k : R.K, Γ.coordinate.point (R.pointsEquiv k) = R.pointsEquiv k ∧
      ∀ j, matrixAdjoint R L k (axis T (Equiv.swap x y j)) = axis T j)
    (ht : TraceCoordinates P (upperBlocks L))
    (hk : ∀ w, ∃ Z : upperBlocks L, blockCharacter L Z.val = blockCharacter L (Y w) ∧
      ∃ D : R.pair.group.Lie, Y w = Z.val + R.pair.embedding D)
    (hr : ∀ Z : upperBlocks L, ∃ U : upperBlocks L, Γ.lie Z.val = U.val ∧
      ∀ j, blockCharacter L U.val j = conj (blockCharacter L Z.val j))
    (he : ∀ σ (Z : upperBlocks L) x, (F σ).value ((V σ).lieAction Z.val x) =
      normalizedExponent d ν σ (blockCharacter L Z.val) * (F σ).value x)
    (hd : d = (Fintype.card T : ℝ)^2)
    (hf : ∀ σ i, Falls σ i →
      HasBlockFunctional (F (exchange σ i)) τ ((blockCharacter L).comp Y) i (upperBlocks L)
        (fun U ↦ normalizedExponent d ν σ (blockCharacter L U.val)))
    (hgen : ∀ (v : Diagonal n)
      (f : (R.action τ.action).IntertwiningMap (V σ₀).compactAction),
      (∀ w, (F σ₀).value (f w) = traceFunctional ((blockCharacter L).comp Y) v w) →
        ∀ w, f w ∈ cyclicSpace (V σ₀).lieAction (F σ₀).spherical)
    (hsub : J.obj.IsSubquotient (V σ₀))
    (hs : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ)
    (hH : H.toForm.Nondegenerate) (hν : Antitone ν)
    (hw : ∀ j, ν (Fin.rev j) = -ν j) :
    ∃ M : SphericalComparison R Γ J (trivialRationalCompactType A) τ ν d,
      (∃ r : ℝ, r ≠ 0 ∧ M.form = pairFormRealScale H r) ∧
      ∀ i : Fin n, d < ν i.castSucc - ν i.succ →
        ∃ u : (trivialRationalCompactType A).isotypic (inCoordinates R J).coaction,
        ∃ v : τ.isotypic (inCoordinates R J).coaction,
          (H.toForm u u).re * (H.toForm v v).re < 0 := by
  choose b hb hk' using hk
  let q := upperBlocks L
  let φ : q →ₗ⁅ℂ⁆ (Full) := L.toLieHom.comp q.incl
  refine spherical_block_signs Γ V F ((blockCharacter L).comp Y) ?_ ?_
    q (fun Z ↦ blockCharacter L Z.val) he Y hY b hb hk' ?_
    K.complexPoints K.regular K.separating ?_ ht φ ?_ ?_ ?_ hd (fun _ ↦ rfl)
    hr ?_ hf hgen hsub hs H hH hν hw
  · intro w
    change (∑ j, ActiveBlock.diagonal (L (Y w)) j) = 0
    rw [sum_diagonal,hy,zero_div]
  · intro m h
    intro w
    funext j
    change ActiveBlock.diagonal (L (Y (R.action τ.action m w))) j =
      ActiveBlock.diagonal (L (Y w)) j
    rw [← hY,← matrixAdjoint_image R L m (Y w)]
    exact diagonal_permutation _ (Equiv.refl _) (hm m h) _ j
  · intro v
    obtain ⟨w,hw'⟩ := hdiag v
    refine ⟨w,fun j ↦ ?_⟩
    change ActiveBlock.diagonal (L (Y w)) j = _
    rw [hw',diagonal_scalarBlocks]
  · intro k
    rw [hΓ]
    exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
  · exact fun _ _ h ↦ Subtype.ext (L.injective h)
  · exact fun Z a b h ↦ Z.property a b (not_le_of_gt h)
  · intro x y h
    let U := Matrix.single x y (1 : ℂ)
    have hU : L.symm U ∈ q := by
      change L (L.symm U) ∈ triangular n T
      rw [L.apply_symm_apply]
      exact triangular_single x y h
    exact ⟨⟨L.symm U,hU⟩,L.apply_symm_apply U⟩
  · intro x y
    obtain ⟨k,hk₁,hk₂⟩ := hn x y
    refine ⟨k,hk₁,fun j w ↦ ?_⟩
    change ActiveBlock.diagonal (L (Y w)) (Equiv.swap x y j) =
      ActiveBlock.diagonal (L (Y (R.action τ.action k w))) j
    rw [← hY,← matrixAdjoint_image R L k (Y w)]
    exact (diagonal_permutation _ _ hk₂ _ j).symm

end SectionNine
end ClassicalFPP
