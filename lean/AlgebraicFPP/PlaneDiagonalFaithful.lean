import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMatrixTangent

/-! The defining representation of the diagonal factor is faithful. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open SectionSeven.Axes ABPTV.InvariantDifferentials CompactFactor RationalComodule Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
open TauCeti.Comodule TauCeti.GeneralLinear
variable {n : ℕ} {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀))]
    {V : Type} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V]
    {k : ℕ} (b : Basis (Fin k) ℂ V)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => DiagonalLaurentCoordinate (Fin n)
local notation "ι" => Fin n × Bool
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ (A)

theorem coordinates_surjective
    (hs : AlgebraicPointsSeparate (A))
    (hc : ∀ a : A, a*a = a → a = 0 ∨ a = 1)
    (ha : IsLinearlyReductive.{0} (A))
    (P : (𝔞) →ₗ⁅ℂ⁆ Matrix (ι) (ι) ℂ)
    (hi : Function.Injective P)
    (hP : ∀ Y : Matrix (ι) (ι) ℂ, (∃ X : 𝔞, P X = Y) ↔ Yᵀ = -Y)
    (r : (A) →ₐc[ℂ] (T))
    (hr : ∀ i, P (coordinateTangentMap r (diagonalLaurentTangent i)) =
      Complex.I • skewUnit (i,true) (i,false))
    (f : ((ι) → ℂ) →ₗ[ℂ] V) (hf : Function.Injective f)
    (h : ∀ D : 𝔞, ∀ v, lieAction V D (f v) = f (P D *ᵥ v)) :
    Function.Surjective (coordinateBialgHom (H := A) b) := by
  letI := torus_tangent_finite (I := Fin n)
  refine closed_of_regular hs hc ha r (regular_paired r P hr hi hP)
    WeightLattice.laurent_separates (CompactTorus.isLinearlyReductive (Fin n)) _ ?_ ?_
  · apply laurent_surjection
    intro i z hz
    obtain ⟨v,hv,hw⟩ := spin_weight_vector i z hz
    refine weight_in_range b r (Pi.single i z) (f v)
      (fun he ↦ hv (hf (he.trans (map_zero f).symm))) ?_
    intro j
    rw [h,hr,hw,map_smul]
  intro D E he
  have hd := (tangent_eq_iff b b D E).mp he
  have e : lieAction V D = lieAction V E := (LinearMap.toMatrix b b).injective hd
  apply hi
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro v
  apply hf
  change f (P D *ᵥ v) = f (P E *ᵥ v)
  rw [←h,←h,e]

#print axioms coordinates_surjective
end ClassicalFPP.OrdinaryGrading.PlaneRotation
