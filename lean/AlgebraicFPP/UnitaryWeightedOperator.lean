import AlgebraicFPP.UnitaryAxisContraction
import AlgebraicFPP.UnitaryCompactCoefficients
import AlgebraicFPP.SpectralCollectRows

/-! The angular coefficient of two successive compact tensor operations. -/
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

open SpectralPolynomial.MatrixUnit Polynomial Finset
variable (C)
local notation "U" => UniversalEnvelopingAlgebra ℂ g

theorem weighted_entries (d : UnitaryBlockDatum p q) (r : Bool)
    (w : Fin d.length → Fin d.length → ℝ) (P' : ℝ[X]) :
    weightedProduct C d r w P' = ∑ v, ∑ u,
      (if raisedRow p q r u = true ∧ raisedRow p q r v = false then
        (w (d.coordinateBlock v) (d.coordinateBlock u) : ℂ) else 0) •
          (C.polynomialUnits P' v u * C.polynomialUnits P' u v) := by
  simp only [weightedProduct,rowProduct,Finset.smul_sum]
  rw [(originalRows d r).collect_pair (fun i j x y ↦
    (w i j : ℂ) • (C.polynomialUnits P' x y * C.polynomialUnits P' y x))]
  simp only [originalRows,raisedRow,ite_smul,zero_smul]

variable {c : (Fin (p+q)) → (Fin (p+q)) → (Fin τ.dim → ℂ) →ₗ[ℂ] (Fin σ.dim → ℂ)}
  {x : Fin τ.dim → ℂ} {φ : Module.Dual ℂ (Fin τ.dim → ℂ)}
  {w : Fin d.length → Fin d.length → ℝ}

theorem weighted_coefficient (hproj : ∀ u v l m, φ (b l m (c v u x)) =
      if u = l ∧ v = m then
        if raisedRow p q r u = true ∧ raisedRow p q r v = false then
          (w (d.coordinateBlock v) (d.coordinateBlock u) : ℂ) else 0
      else 0)
    (P' : ℝ[X]) :
    (∑ v, ∑ u, ∑ l, ∑ m, φ (b l m (c v u x)) •
      (C.polynomialUnits P' v u * C.polynomialUnits P' l m)) = weightedProduct C d r w P' := by
  rw [C.weighted_entries]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ ?_
  rw [sum_eq_single u]
  · rw [sum_eq_single v]
    · rw [hproj,if_pos ⟨rfl,rfl⟩]
    · intro m _ hm
      rw [hproj,if_neg (fun he ↦ hm he.2.symm),zero_smul]
    simp
  · intro l _ hl
    refine sum_eq_zero fun m _ ↦ ?_
    rw [hproj,if_neg (fun he ↦ hl he.1.symm),zero_smul]
  simp

end UnitaryMatrixCoordinates

end ClassicalFPP
