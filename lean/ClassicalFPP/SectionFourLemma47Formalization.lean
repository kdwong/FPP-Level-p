import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma47OriginalMultiplicity
import ClassicalFPP.SectionFourLemma47ProductConstituents
import ClassicalFPP.SectionFourLemma47RankZero
import ClassicalFPP.SectionFourOriginalPieriDifferential

/-! Lemma 4.7 for the enlarged ordinary symplectic inducing datum. -/

noncomputable section
open Langlands.HarishChandra
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (l : ℕ) : FiniteDimensional ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) :=
  Module.Finite.of_injective (LieAlgebra.Symplectic.sp (Fin l) ℝ).incl.toLinearMap Subtype.val_injective

/-- The actual upper symmetric square in the original noncompact representation. -/
@[instance_reducible] def lemma47SymmetricSquare (n : ℕ) :
    RationalRepresentation (compactSymplecticCoordinateAlgebra n) (symmetricMatrices (Fin n)) :=
  Classical.choose (exists_symplecticNativeUpperCoaction (originalNativeSymplecticMatrixCoordinates n)
    (originalNativeCompactWeightData n) (compactCoordinateAlgebraicPointsSeparate n))

theorem lemma47SymmetricSquare_matrixAction (n : ℕ) :
    originalCompactMatrixAction n (lemma47SymmetricSquare n) = symmetricMatrixLieHom := by
  obtain ⟨f, hf⟩ := (Classical.choose_spec (exists_symplecticNativeUpperCoaction
    (originalNativeSymplecticMatrixCoordinates n) (originalNativeCompactWeightData n)
      (compactCoordinateAlgebraicPointsSeparate n))).1
  exact originalUpperCoaction_matrixAction n (lemma47SymmetricSquare n) f hf

theorem lemma47SymmetricSquare_atPoint (n : ℕ)
    (p : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ))
    (u : symmetricMatrices (Fin n)) :
    ClassicalFPP.RationalComodule.atPoint p.ofConv (lemma47SymmetricSquare n) u =
      symmetricCongruence ((originalNativeSymplecticMatrixCoordinates n).points p).val u :=
  (Classical.choose_spec (exists_symplecticNativeUpperCoaction
    (originalNativeSymplecticMatrixCoordinates n) (originalNativeCompactWeightData n)
    (compactCoordinateAlgebraicPointsSeparate n))).2 p u

/-- The upper first level has no constituents in rank zero. -/
theorem lemma47_zero_no_upper_neighbours (δ τ : CompactType (compactSymplecticCoordinateAlgebra 0)) :
    ¬ τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare 0)) := by
  rintro ⟨f, hf⟩
  apply hf
  let : Subsingleton (symmetricMatrices (Fin 0)) := inferInstance
  exact LinearMap.ext fun v ↦ Subsingleton.elim _ _

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "C" => ℂ ⊗[ℝ] A₀
local notation "A" => (Nat.succ m)
local notation "V" δ => (Fin (δ).dim → ℂ)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "ρ" δ => originalCompactMatrixAction (n + 1) (δ).action
local notation "H" => matrixDiagonalLie (n + 1)
local notation "χ" β => (matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H → ℂ)

private local instance (δ : CompactType A₀) : LieRingModule (Matrix I I ℂ) (V δ) :=
  LieRingModule.compLieHom (V δ) (ρ δ)
private local instance (δ : CompactType A₀) : LieModule ℂ (Matrix I I ℂ) (V δ) :=
  LieModule.compLieHom (V δ) (ρ δ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
local notation "label" => (lemma47ProductBlockLabel (n := n) (m := m) (R := R) (j := j) (b := b) e)
local notation "pos" => (lemma47ProductBlockPosition (n := n) (m := m) (R := R) (j := j) (b := b) e)
local notation "ρK" δ => matrixBlockPointRepresentation label (δ).action
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n + 1) (m := m)
  (R := R) (j := j) (b := b) e d hd he)
local notation "std" => (lemma47SplitStandardModule (n := n + 1) (m := m)
  (R := R) (j := j) (b := b) e d hd he)

include e d hd he in
/-- Lemma 4.7 in positive rank. The two assertions concern the
original normalized standard module and each compact product
constituent contributing to the upper first level, respectively. -/
theorem lemma47_positive_rank
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (Y : HC.{0} (splitSymplecticPresentation m).pair)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) (u : Y.obj.V) (hu : u ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ, originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u =
      ((A : ℂ) * X.trace) • u)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u = 0)
    (δ : CompactType A₀) (μ : I → ℤ) (e₀ : Row ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hμdom : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (t : Lemma47SplitBlock R j b → ℂ) :
    let S := std A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y) t
    let Z := indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
    (letI := S.coaction
     letI := δ.action
     Module.finrank ℂ (TauCeti.Comodule.Hom ℂ C (V δ) S.V) = 1) ∧
    ∀ (τ : CompactType A₀) (ν : I → ℤ),
      Antitone ν → ν 0 ≤ (A : ℤ) + 1 →
      (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) →
      τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare (n + 1))) →
      ∀ (U : Subrepresentation (ρK τ)), IsAtom U →
      lemma47ProductContributes e d hd he Z.coaction τ U →
      ∃ (κ : I → ℤ) (v : U.toSubmodule), (v : V τ) ≠ 0 ∧
        (v : V τ) ∈ weightSpace (V τ) (χ κ) ∧
        (∀ i j, label i = label j → pos i < pos j → (ρ τ) (Matrix.single i j (1 : ℂ)) v = 0) ∧
        (lemma47ProductWeight e κ).RaisedOnce (A : ℤ) k := by
  intro S Z
  refine ⟨lemma47_original_multiplicity e d hd he A (Nat.succ_pos m) k hk Y hY u hu hscalar hlower
    δ μ e₀ hμ hδ t, ?_⟩
  intro τ ν hνdom hcap hτ hocc U hU hcon
  obtain ⟨κ, v, hv, hvD, hvE⟩ := lemma47_product_exists_highest_weight e d hd he Z.coaction τ ν hτ U hcon
  have hcap' (i : I) : ν i ≤ (A : ℤ) + 1 :=
    (hνdom (show (0 : I) ≤ i from Fin.zero_le i)).trans hcap
  refine ⟨κ, v, hv, hvD, hvE, ?_⟩
  exact lemma47_original_product_constituent e d hd he A (Nat.succ_pos m) k hk Y hY u hu hscalar hlower
    δ τ (lemma47SymmetricSquare (n + 1)) (lemma47SymmetricSquare_matrixAction (n + 1)) hocc
    μ ν e₀ hμ hμdom hνdom hcap' hδ hτ U hU κ v hv hvD hvE hcon

end ClassicalFPP.SectionFour
