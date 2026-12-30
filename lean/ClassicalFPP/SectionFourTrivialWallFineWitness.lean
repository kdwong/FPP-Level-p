import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma47Formalization
import ClassicalFPP.SectionFourTrivialCoarseConstituents
import ClassicalFPP.SectionFourTrivialLocalWeights
import ClassicalFPP.SectionFourTrivialWallOrder

/-! Highest-weight bounds on the compact constituent contributing at a wall. -/

noncomputable section
open Langlands.HarishChandra
open Matrix WithConv LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m
local notation "K₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "Vec" τ => (Fin (τ).dim → ℂ)
local notation "ρ" τ => originalCompactMatrixAction (n + 1) (τ).action
local notation "H" => matrixDiagonalLie (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "χ" β => (matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H → ℂ)

private local instance (l : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin l) ℝ) := isKilling_sp
private local instance (τ : CompactType K₀) : LieRingModule (Matrix I I ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (ρ τ)
private local instance (τ : CompactType K₀) : LieModule ℂ (Matrix I I ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (ρ τ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
local notation "fine" => (lemma47ProductBlockLabel (n := n) e)
local notation "axes" => (lemma47ProductAxes.trans e)
local notation "w" => @lemma47SplitAxis (n + 1) (Fin m) J₀ I₀ e d
local notation "B₀" => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w)
local notation "a₀" => lemma47NativePointOfMatrix (n + 1) (lemma47CompactIsotropicFrame e)
local notation "indcoef" => (lemma47SplitInducingCoefficient (n := n + 1) e d hd he)

/-- At a coarsening with a single merged fiber, a compact constituent
contributing to the original inducing representation has a highest weight
with the trace and coordinate bounds of Proposition 4.10 on that fiber.
At an exchange the merged fiber consists of the two exchanged blocks.
At an end it consists of the residual block and the vanishing line. -/
theorem lemma47_wall_highest_and_fine_weight_bounds
    {G : Type} [Fintype G] [DecidableEq G] (φ : Option J₀ → G) (a : G)
    (hφ : ∀ {x y}, φ x ≠ a → φ x = φ y → x = y)
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ i, 0 < k i)
    (Y : HC.{0} (splitSymplecticPresentation m).pair)
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).IsIrreducible) (u₀ : Y.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) Y).coaction X u₀ = ((A : ℂ) * X.trace) • u₀)
    (hlower : ∀ X : symmetricMatrices (Fin m), Y.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) u₀ = 0)
    (δ τ : CompactType K₀) (μ ν : I → ℤ) (e₀ : Row ≃ I)
    (hμ : ∀ i, μ i = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm i))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ i, ν i ≤ (A : ℤ) + 1)
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (D).IsHighestWeight τ (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (hocc : τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare (n + 1))))
    (U : Subrepresentation (matrixBlockPointRepresentation (φ ∘ fine) τ.action)) (hU : IsAtom U) :
    let Z := indcoef A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) Y)
    ∀ (F : (Vec τ) →ₗ[ℂ] Z.V), (∃ v ∈ U.toSubmodule, F (atPoint (a₀).ofConv τ.action v) ≠ 0) →
      (∀ (p : B₀ →ₐ[ℂ] ℂ) (v : Vec τ),
        F (atPoint (p.comp (lemma47SplitCompactComplexRestriction (n := n + 1) w).toAlgHom) τ.action v) =
          atPoint p Z.coaction (F v)) →
      ∃ (ξ : I → ℤ) (u : U.toSubmodule), (u : Vec τ) ≠ 0 ∧
        (u : Vec τ) ∈ weightSpace (Vec τ) (χ ξ) ∧
        (∀ i l, (φ ∘ fine) i = (φ ∘ fine) l → lemma47WallOrder e i < lemma47WallOrder e l →
          (ρ τ) (Matrix.single i l (1 : ℂ)) u = 0) ∧
        ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
          (∑ i, if (φ ∘ fine) i = a then ξ i else 0) =
            (∑ i, if (φ ∘ fine) i = a then
              (EnlargedCompactWeight.original (A : ℤ) k).row ((axes).symm i) else 0) + 2 * ε ∧
          (∀ i, (φ ∘ fine) i = a → ξ i ≤ (A : ℤ) + ε) ∧
          (∀ i l, i ≠ l → (φ ∘ fine) i = a → (φ ∘ fine) l = a → ξ i + ξ l ≤ 2 * (A : ℤ) + ε) ∧
        ∃ (κ : I → ℤ) (z : U.toSubmodule), (z : Vec τ) ≠ 0 ∧
          (z : Vec τ) ∈ weightSpace (Vec τ) (χ κ) ∧
          (lemma47ProductWeight e κ).RaisedOnce (A : ℤ) k := by
  intro Z F hF hcov
  obtain ⟨V, hV, hVU, hcon⟩ := lemma47_coarse_contribution_refines (r := n)
    (m := m) (R := R) (j := j) (b := b) (T := Z.V) e d hd he φ τ Z.coaction U F hF hcov
  obtain ⟨κ, z, hz, hzD, hzE⟩ := lemma47_product_exists_highest_weight (n := n)
    (m := m) (R := R) (j := j) (b := b) (T := Z.V) e d hd he Z.coaction τ ν hτ V hcon
  have hw := lemma47_original_product_constituent (n := n) (m := m) (R := R) (j := j) (b := b)
    e d hd he A hA k hk Y hY u₀ hu₀ hscalar hlower
    δ τ (lemma47SymmetricSquare (n + 1)) (lemma47SymmetricSquare_matrixAction (n + 1)) hocc
    μ ν e₀ hμ hμdom hνdom hcap hδ hτ V hV κ z hz hzD hzE hcon
  let eqv := matrixBlockPointSubspaceEquiv (n := n + 1) (J := G) (φ ∘ fine) (V := Vec τ) τ.action
  let Ulie := eqv U
  have hUlie : IsAtom Ulie := (eqv.isAtom_iff U).mpr hU
  have hzU : (z : Vec τ) ∈ Ulie := hVU z.property
  obtain ⟨ξ, u, huU, hu, huD, huE⟩ :=
    matrixBlock_exists_highest_integral_weight (φ ∘ fine) (lemma47WallOrder e) Ulie κ z hzU hz hzD
  have hμcap (i : I) : μ i ≤ (A : ℤ) := by
    rw [hμ]
    rcases e₀.symm i with (i | i) | ((i | i) | i) <;>
      simp [EnlargedCompactWeight.row, EnlargedCompactWeight.original]
  have hrow (β : I → ℤ) (i : I) : (lemma47ProductWeight e β).row ((axes).symm i) = β i :=
    (lemma47ProductWeight_row e β ((axes).symm i)).trans (congrArg β ((axes).apply_symm_apply i))
  have huweight : HasDiagonalWeight (Vec τ) (fun i ↦ (lemma47ProductWeight e ξ).row ((axes).symm i)) := by
    refine ⟨u, hu, fun h ↦ ?_⟩
    have hh := (mem_weightSpace _ _).mp huD h
    change (ρ τ) (h : Matrix I I ℂ) u = _ at hh ⊢
    simpa only [hrow] using hh
  obtain ⟨hc, hp⟩ := lemma47_original_target_product_caps
    δ τ (lemma47SymmetricSquare (n + 1)) (lemma47SymmetricSquare_matrixAction (n + 1)) hocc
    (A : ℤ) μ ν hμcap hμdom hνdom hcap hδ hτ (lemma47ProductWeight e ξ) (axes) huweight
  have hzD' : (z : Vec τ) ∈ (weightSpace (Vec τ) (χ fun i ↦
      (lemma47ProductWeight e κ).row ((axes).symm i))).toSubmodule := by
    change (z : Vec τ) ∈ weightSpace (Vec τ) (χ fun i ↦ (lemma47ProductWeight e κ).row ((axes).symm i))
    simpa only [hrow] using hzD
  have hcap' (i : I) : ξ i ≤ (A : ℤ) + 1 := by
    simpa only [hrow] using hc ((axes).symm i)
  have hpair' (i l : I) (hne : i ≠ l) : ξ i + ξ l ≤ 2 * (A : ℤ) + 1 := by
    simpa only [hrow] using hp ((axes).symm i) ((axes).symm l) (fun h ↦ hne ((axes).symm.injective h))
  have hweights := matrixBlock_local_bounds_of_single_raise (φ ∘ fine) (lemma47WallOrder e)
    (lemma47ProductWeight e κ) hw (axes) a (lemma47WallLabel_plane e φ)
    (lemma47WallOrder_first_outside e φ a hφ) (fun _ _ _ h ↦ lemma47WallOrder_injective e h)
    Ulie hUlie ξ u huU hu huD huE (z : Vec τ) hzU hz hzD' hcap' hpair'

  obtain ⟨ε, hε, htrace, hentries, hpairs⟩ := hweights
  exact ⟨ξ, ⟨u, huU⟩, hu, huD, huE, ε, hε, htrace, hentries, hpairs, ⟨κ, ⟨z, hzU⟩, hz, hzD, hw⟩⟩

end ClassicalFPP.SectionFour
