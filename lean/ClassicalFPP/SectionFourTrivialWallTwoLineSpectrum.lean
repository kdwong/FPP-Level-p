import ClassicalFPP.SectionFourTwoLineNativeBlock
import ClassicalFPP.SectionFourTrivialWallRotation
import ClassicalFPP.SectionFourLemma47Original

/-! The spectral bound for the actual two-line exchange rotation. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

local notation "K₂" => typeAGeneralLinearOrthogonalSubgroup (Fin 2)
local notation "O₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin 2) ℝ)
local notation "I_K" => 𝓘(ℝ, ↥O₂)

private local instance : ChartedSpace ↥O₂ K₂ := typeAOrthogonalChartedSpace (0 : Fin 2)
private local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W
private local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

section TwoLineSpectrum

variable {r : ℕ} {B L : Type} [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L]
local notation "Idx" => Fin (r + 1)
local notation "A₀" => compactSymplecticCoordinateAlgebra (r + 1)
local notation "H₀" => matrixDiagonalLie (r + 1)
local notation "Q" β => (matrixRowWeight (r + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H₀ → ℂ)

private local instance (k : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin k) ℝ) := isKilling_sp

local notation "Vec" τ => (Fin (τ).dim → ℂ)
private local instance (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) :
    LieRingModule (Matrix Idx Idx ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)
private local instance (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) :
    LieModule ℂ (Matrix Idx Idx ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)

variable (f : Fin 2 ⊕ L ≃ Fin (r + 1)) (label : Fin (r + 1) → B)
  (hlabel : label (f (.inl 0)) = label (f (.inl 1)))
  (τ : CompactType (compactSymplecticCoordinateAlgebra (r + 1)))

local notation "i₀" => f (.inl 0)
local notation "j₀" => f (.inl 1)
local notation "V" => Vec τ
local notation "c" => τ.action


/-- Every eigenvalue of the actual imaginary rotation differential on an
irreducible block constituent has norm at most its highest-weight spread
on the two-line block. -/
theorem twoLineBlockConstituent_rotation_norm_le
    (ord : Idx → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (S : Subrepresentation (matrixBlockPointRepresentation (n := r + 1) (J := B)
      («V» := (Fin τ.dim → ℂ)) label τ.action)) (hS : IsAtom S)
    (μ : Idx → ℤ) (u : V) (hu : u ∈ S.toSubmodule) (hu0 : u ≠ 0)
    (hμ : u ∈ weightSpace V (Q μ))
    (hupper : ∀ i j, label i = label j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (hspan : (⨆ β : Idx → ℤ, weightSpace V (Q β)) = ⊤)
    (hi : ∀ a, label a = label (i₀) → ord (i₀) ≤ ord a)
    (hj : ∀ a, label a = label (j₀) → ord a ≤ ord (j₀))
    :
    let τ₂ := twoLineBlockConstituentRepresentation f label hlabel τ.action S
    let hτ₂ := twoLineBlockConstituent_smooth f label hlabel τ.action S
    ∀ (s : ℂ), (imaginaryFiniteRepresentationDifferential inferInstance τ₂ hτ₂
      (rootCompactGenerator («I» := I_K) twoLineCompactRotation twoLineCompactRotation_geometry.2.1)).HasEigenvalue s →
    ‖s‖ ≤ ((μ (i₀) - μ (j₀) : ℤ) : ℝ) := by
  intro τ₂ hτ₂ s hs
  obtain ⟨v, hv⟩ := hs.exists_hasEigenvector
  have hv0 : (v : V) ≠ 0 := by
    intro hz
    exact hv.2 (Subtype.ext hz)
  have hne : i₀ ≠ j₀ := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (f.injective h))
  let R : Matrix Idx Idx ℂ := Matrix.single (j₀) (i₀) 1 - Matrix.single (i₀) (j₀) 1
  have he := twoLineBlockConstituent_imaginaryDifferential f label hlabel c S v
  have heig := congrArg (S.toSubmodule.subtype : S.toSubmodule → V) hv.apply_eq_smul
  change ((imaginaryFiniteRepresentationDifferential inferInstance τ₂ hτ₂
    (rootCompactGenerator («I» := I_K) twoLineCompactRotation twoLineCompactRotation_geometry.2.1) v
    : S.toSubmodule) : V) = s • (v : V) at heig
  have he' : s • (v : V) = Complex.I • originalCompactMatrixAction (r + 1) c
      (Matrix.single (i₀) (j₀) (1 : ℂ) - Matrix.single (j₀) (i₀) 1) (v : V) :=
    heig.symm.trans he
  have hR : Matrix.single (i₀) (j₀) (1 : ℂ) - Matrix.single (j₀) (i₀) 1 = -R :=
    (neg_sub _ _).symm
  rw [hR, map_neg, LinearMap.neg_apply, smul_neg, ← neg_smul] at he'
  change s • (v : V) = (-Complex.I) • ⁅R, (v : V)⁆ at he'
  have hev : ⁅R, (v : V)⁆ = (s / (-Complex.I)) • (v : V) := by
    calc
      _ = (-Complex.I)⁻¹ • ((-Complex.I) • ⁅R, (v : V)⁆) :=
        (inv_smul_smul₀ (neg_ne_zero.mpr Complex.I_ne_zero) _).symm
      _ = _ := by rw [← he', smul_smul, mul_comm (-Complex.I)⁻¹ s, ← div_eq_mul_inv]
  calc
    ‖s‖ = ‖s / (-Complex.I)‖ := by rw [norm_div, norm_neg, Complex.norm_I, div_one]
    _ ≤ _ := matrixBlockPointSubrepresentation_rotation_generator_norm_le τ label ord hord S hS
      μ u hu hu0 hμ hupper hspan (i₀) (j₀) hne hlabel hi hj (s / (-Complex.I)) v v.property hv0 hev


end TwoLineSpectrum
end ClassicalFPP.SectionFour

