import ClassicalFPP.SectionFiveQuaternionicProductConnected
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalTangent
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-! The original compact quaternionic group fixes the full enveloping center. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

private theorem connected_fixed_of_tangent_zero
    {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    [AddCommGroup V] [Module ℂ V]
    (hB : AlgebraicPointsSeparate B)
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (d : TauCeti.Comodule ℂ B V) (v : V)
    (hv : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
      LinearMap.tensorComponent (tangentFunctional B D) (d.coact v) = 0) :
    d.coact v = v ⊗ₜ[ℂ] (1 : B) := by
  letI := d
  letI : TauCeti.Comodule ℂ B ℂ := TauCeti.Comodule.trivial
  let f : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  have hf : f 1 = v := one_smul ℂ v
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (c : ℂ) :
      f (lieAction (B := B) ℂ D c) = lieAction (B := B) V D (f c) := by
    have hz : lieAction (B := B) ℂ D c = 0 := by
      change LinearMap.tensorComponent (tangentFunctional B D) (c ⊗ₜ[ℂ] (1 : B)) = 0
      rw [LinearMap.tensorComponent_tmul]
      have ht : tangentFunctional B D 1 = 0 := by
        change Coalgebra.counit (D.val 1) = 0
        simp
      rw [ht, zero_smul]
    rw [hz, map_zero]
    change 0 = (lieAction (B := B) V D) (c • v)
    rw [map_smul]
    change 0 = c • LinearMap.tensorComponent (tangentFunctional B D) (d.coact v)
    rw [hv, smul_zero]
  have hcol := colinear_of_lieIntertwining_of_connected hB hconn f hd
  have he := LinearMap.congr_fun hcol (1 : ℂ)
  change f.rTensor B ((1 : ℂ) ⊗ₜ[ℂ] (1 : B)) = d.coact (f 1) at he
  rw [LinearMap.rTensor_tmul, hf] at he
  exact he.symm

namespace SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The adjoint coaction of the original compact product fixes every
central element of the enveloping algebra of the original quaternionic Lie algebra. -/
theorem originalQuaternionic_envelopingCenter_fixed
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ G)) :
    (EnvelopingCoaction.comodule (P).adjoint (P).preservesBracket).coact z.val =
      z.val ⊗ₜ[ℂ] (1 : A) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective (P).inclusion.toLinearMap (P).injective_inclusion
  apply connected_fixed_of_tangent_zero
    (quaternionicCompactProductAlgebraicPointsSeparate p q)
    (quaternionicCompactProductCoordinate_connected p q)
  intro D
  have he := EnvelopingCoaction.differential_adjoint (P).adjoint (P).preservesBracket
    D ((P).inclusion D) ((P).adjoint_differential D) z.val
  change LinearMap.tensorComponent (tangentFunctional A D)
    ((EnvelopingCoaction.comodule (P).adjoint (P).preservesBracket).coact z.val) = _ at he
  rw [he, (Subalgebra.mem_center_iff.mp z.property (UniversalEnvelopingAlgebra.ι ℂ ((P).inclusion D))),
    sub_self]

end SectionFive
end ClassicalFPP
