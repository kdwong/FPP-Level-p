import AlgebraicFPP.UnitaryGeneratorMatrix
import AlgebraicFPP.UnitaryCompactCoefficients
import AlgebraicFPP.UnitaryExtremalPBW

/-! A common finite filtration degree for all entries of one real polynomial. -/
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
open Representations Polynomial TauCeti.UniversalEnvelopingAlgebra
local notation:max "E₀" m:arg => envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m
local notation:max "j₀" m:arg => envelopingPBWEmbedding P R.preservesBracket R.separates R.adjoint_differential m
local notation "Res" => P.compactRestrictionFunctor
local notation "K₀" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ (L := g)

variable (C)

theorem polynomial_pbw (P' : ℝ[X]) :
    ∃ (m : ℕ) (u : (I) → (I) → (E₀ m).V), ∀ i j, (j₀ m) (u i j) = C.polynomialUnits P' i j := by
  let n (i j : I) := (exists_mem_pbwFiltration ℂ g (C.polynomialUnits P' i j)).choose
  let m := Finset.univ.sup fun i ↦ Finset.univ.sup (n i)
  have hm (i j : I) : C.polynomialUnits P' i j ∈ pbwFiltration ℂ g m := by
    have h : n i j ≤ m :=
      le_trans (Finset.le_sup (f := n i) (Finset.mem_univ j))
        (Finset.le_sup (f := fun l ↦ Finset.univ.sup (n l)) (Finset.mem_univ i))
    exact pbwFiltration_mono ℂ g h (exists_mem_pbwFiltration ℂ g _).choose_spec
  exact ⟨m,fun i j ↦ ⟨_,hm i j⟩,fun _ _ ↦ rfl⟩

theorem polynomial_pbw_action (P' : ℝ[X]) (m : ℕ) (u : (I) → (I) → (E₀ m).V)
    (hu : ∀ i j, (j₀ m) (u i j) = C.polynomialUnits P' i j)
    (T : K) (a d : I) (hT : C.compactMatrixMap T = single a d 1) (i j : I) :
    (E₀ m).action (P.inclusion T) (u i j) =
      (if d = i then u a j else 0) - (if a = j then u i d else 0) := by
  have he : P.inclusion T = C.generatorUnit a d :=
    C.lie.injective (hT.trans (C.lie_generatorUnit a d).symm)
  have hj : Function.Injective (j₀ m) := fun _ _ h ↦ Subtype.ext h
  apply hj
  rw [he,envelopingPBWEmbedding_action,map_sub,hu]
  have h := C.polynomialUnits_covariant P' a d i j
  unfold SpectralPolynomial.MatrixUnit.comm generatorMatrix at h
  rw [h]
  split_ifs <;> simp only [hu,map_zero]

end UnitaryMatrixCoordinates

end ClassicalFPP
