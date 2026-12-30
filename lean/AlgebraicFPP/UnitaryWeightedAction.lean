import AlgebraicFPP.UnitaryWeightedOperator
import AlgebraicFPP.PieriTensorAction
import AlgebraicFPP.UnitaryGeneratorAdjoint

/-! The two successive operators on the initial grade and on the selected Hermitian representation. -/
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

open Polynomial
variable (C) {Y : Type} [AddCommGroup Y] [Module ℂ Y]

def evaluatedEntries (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y) (P' : ℝ[X]) (u v : I) :
    Module.End ℂ Y :=
  UniversalEnvelopingAlgebra.lift ℂ ρ (C.polynomialUnits P' u v)

theorem weighted_evaluation
    {c : (I) → (I) → (Vᶜ τ) →ₗ[ℂ] (Vᶜ σ)}
    {x : Vᶜ τ} {φ : Module.Dual ℂ (Vᶜ τ)}
    {w : Fin d.length → Fin d.length → ℝ}
    (hproj : ∀ u v l m, φ (b l m (c v u x)) =
      if u = l ∧ v = m then
        if raisedRow p q r u = true ∧ raisedRow p q r v = false then
          (w (d.coordinateBlock v) (d.coordinateBlock u) : ℂ) else 0
      else 0)
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y) (P' : ℝ[X]) (l : (Vᶜ τ) →ₗ[ℂ] Y)
    (v : Y) (hl : ∀ y, l y = φ y • v) :
    let E := C.evaluatedEntries ρ P'
    entryAction c E (entryAction b E l) x =
      UniversalEnvelopingAlgebra.lift ℂ ρ (weightedProduct C d r w P') v := by
  intro E
  rw [← C.weighted_coefficient hproj]
  simp only [entryAction_apply,E,evaluatedEntries,hl,map_sum,map_smul,map_mul,
    LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply]

theorem negative_of_positive_scalar {X : Representations.{0} P}
    [Nontrivial (Vᶜ τ)] (G : PositiveForm (Vᶜ τ)) (Q : PositiveForm (Vᶜ σ))
    (H : X.InvariantHermitianForm F.conjugation) (f : (Vᶜ τ) →ₗ[ℂ] X.V)
    (hf : ∀ x y, G.form x y = H.toForm (f x) (f y)) (hs : Supported b (raisedRow p q r))
    (P' : ℝ[X]) (z : ℂ) (hz : 0 < z.re)
    (he : let E := C.evaluatedEntries X.action P'
      entryAction (reverseAdjoint b G Q) E (entryAction b E f) = z • f) :
    ∃ y, let u := entryAction b (C.evaluatedEntries X.action P') f y
         (H.toForm u u).re < 0 := by
  refine entryAction_negative b G _ Q H.toForm f hf ?_ z hz he
  intro i j h x y
  obtain ⟨hi,hj⟩ := hs i j h
  exact C.polynomial_adjoint H P' i j (by
    intro e
    rw [raisedRow,e] at hi
    exact Bool.noConfusion (hi.symm.trans hj)) x y

end UnitaryMatrixCoordinates

end ClassicalFPP
