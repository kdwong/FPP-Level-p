import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneClassDerivative
import AlgebraicFPP.PlaneToralFunctional

/-! Injectivity of restriction of class functions to a regular torus. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 490000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule TauCeti.Comodule WithConv CompactFactor SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
local notation "𝔤" => AlgebraicGroupLieAlgebra ℂ A
local notation "U" => UniversalEnvelopingAlgebra ℂ (𝔤)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ε" => (Coalgebra.counit : A →ₗ[ℂ] ℂ)
local notation "Δ" => (Coalgebra.comul : A →ₗ[ℂ] A ⊗[ℂ] A)
local notation "sw" => TensorProduct.comm ℂ A A
local notation "reg" => (inferInstance : TauCeti.Comodule ℂ A A)


variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hs : AlgebraicPointsSeparate A) (hc : ∀ a : A, a*a = a → a = 0 ∨ a = 1)

include hs hc in
theorem zero_of_jet (a : A) (h : ∀ u, jet a u = 0) : a = 0 := by
  have he := zero_of_invariant_derivations hs hc (fun u : U ↦ operator u a) h
    (fun D u ↦ ⟨i₀ D * u,by change operator (i₀ D * u) a = _; rw [map_mul,operator_ι,End.mul_apply]; rfl⟩) 1
  rwa [map_one,End.one_apply] at he

omit [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)] in
theorem jet_in_range (r : A →ₐc[ℂ] B) (D : AlgebraicGroupLieAlgebra ℂ B)
    {a : A} (ha : r a = 0) (n : ℕ) : jet a (i₀ (coordinateTangentMap r D) ^ n) = 0 := by
  have H : r (operator (i₀ (coordinateTangentMap r D) ^ n) a) = 0 := by
    induction n with
    | zero => rw [pow_zero,map_one,End.one_apply,ha]
    | succ n ih =>
      rw [pow_succ',map_mul,operator_ι,End.mul_apply]
      change r ((coordinateTangentMap r D).val _) = _
      rw [coordinate_derivation,ih,map_zero]
  rw [jet_apply,←CoalgHomClass.counit_comp_apply r,H,map_zero]

/-- It suffices that one element of the subgroup have an adjoint orbit
whose tangent space, together with the tangent of the subgroup,
spans the Lie algebra of the connected group. -/
def Regular (r : A →ₐc[ℂ] B) : Prop :=
  ∃ D : AlgebraicGroupLieAlgebra ℂ B, ∀ X : AlgebraicGroupLieAlgebra ℂ A,
    ∃ Y : AlgebraicGroupLieAlgebra ℂ B, ∃ Z : AlgebraicGroupLieAlgebra ℂ A,
      X = coordinateTangentMap r Y + ⁅Z,coordinateTangentMap r D⁆

include hs hc in
theorem Central.zero_of_restriction {a : A} (h : Central a)
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)] (r : A →ₐc[ℂ] B)
    (hr : Regular r) (ha : r a = 0) : a = 0 := by
  obtain ⟨D,hD⟩ := hr
  exact zero_of_jet hs hc a (zero_on_enveloping (coordinateTangentMap r).toLinearMap
    D hD (jet a) (h.invariant hs) (fun Y ↦ jet_in_range r Y ha))

#print axioms Central.zero_of_restriction
end ClassicalFPP.ABPTV.InvariantDifferentials
