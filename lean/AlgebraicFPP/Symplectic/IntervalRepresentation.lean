import AlgebraicFPP.Symplectic.CompactCoefficient
import AlgebraicFPP.Symplectic.ProjectedVariation
import AlgebraicFPP.Symplectic.UnitaryCompactInterval

/-! Compact data for the tensor test in a pair of standard modules. -/

noncomputable section
open CategoryTheory WithConv Matrix
open ClassicalFPP.RationalComodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryBlockDatum

variable {R g W : Type} [CommRing R] [HopfAlgebra ℂ R]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates R g} [P.Presentation]
    [AddCommGroup W] [Module ℂ W] {X : Representations.{0} P}
    {p q : ℕ}
local notation "V[" n "]" => Fin n → ℂ

variable (d : UnitaryBlockDatum p q)

/-- Compact maps into an actual ordinary family, a tensor projection
and the normalized long intertwiner. The affine action on the projected
space and nonvanishing of the leading term will be deduced. -/
structure IntervalRepresentation (a b : Fin d.length) (r : Bool)
    (S : Finset (d.Pairs a)) (i : d.Pairs a) (Q : LocalForm)
    (D : CompactVariation X W) extends CompactRay Q where
  m : ℕ
  lowest : (V[m]) →ₗ[ℂ] X.V
  nonzero : lowest ≠ 0
  stable : ∀ (k : WithConv (R →ₐ[ℂ] ℂ)) v,
    atPoint k.ofConv X.coaction (lowest v) ∈ LinearMap.range lowest
  weight : Fin m → (k : Fin d.length) → d.Pairs k → ℝ
  angular : ∀ k, a ≤ k → k ≤ b → ∀ j : d.Pairs k, ∃ H : g,
    (∀ v, X.action H (lowest (Pi.basisFun ℂ (Fin m) v)) =
      ((d.entry r a + weight v k j : ℝ) : ℂ) • lowest (Pi.basisFun ℂ (Fin m) v)) ∧
    ∀ x, D.value (X.action H x) = ((2 * (d.block k).content : ℝ) : ℂ) • D.value x
  l : ℕ
  tangent : Matrix (d.Pairs a) (d.Pairs a) ℂ →ₗ[ℂ] g
  split : ∀ Y, D.slope (tangent Y) = ∑ j ∈ S, Y j j
  tensor : Matrix (d.Pairs a) (d.Pairs a) ℂ → (V[m]) →ₗ[ℂ] (V[l])
  source : (V[l]) →ₗ[ℂ] (g ⊗[ℂ] (V[m]))
  pure : ∀ Y v, source (tensor Y v) = tangent Y ⊗ₜ[ℂ] v
  project : Module.End ℂ (V[l])
  highest : ∀ v, (∀ k, a ≤ k → k ≤ b → ∀ j, weight v k j = d.entry (!r) k) →
    project (tensor (Matrix.single i i 1) (Pi.basisFun ℂ (Fin m) v)) =
      tensor (Matrix.single i i 1) (Pi.basisFun ℂ (Fin m) v)
  target : (V[n]) →ₗ[ℂ] X.V
  injective : Function.Injective target
  occurrence : ∀ s t z, CompactVariation.tensorAction (S := X) lowest (D.act s t)
    (source (project z)) ∈ LinearMap.range target
  normalized : ∀ t : Ray, ∃ T : D.series true (t.val : ℂ) ⟶ D.series false (-(t.val : ℂ)),
    (∀ v, D.transported T (lowest v) = lowest v) ∧
    ∀ x, D.transported T (target x) = target (A t *ᵥ x)
  product : ∀ t, ∃ L : List (Matrix (Fin n) (Fin n) ℂ), complementary t = L.prod ∧
    ∀ T ∈ L, d.ProjectedFactor a b r S t T

end ClassicalFPP.UnitaryBlockDatum
