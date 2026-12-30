import AlgebraicFPP.Symplectic.ScalarOfCommuting
import AlgebraicFPP.LeviTypeIdeal

/-! A compact Levi type whose highest weight extends to a Lie algebra character. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 990000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)


local notation "L" => Q.l.comap P.k.incl
open HighestVector

/-- The differential of the occurring compact type kills the kernel
of the character. Every element of the Cartan acts by its highest weight. -/
theorem levi_character_action (τ : LeviCompactType B) (ζ : C.Weight)
    (hζ : C.IsLeviHighestWeight τ ζ) (f : L →ₗ[ℂ] ℂ)
    (hf : ∀ X Y : L, f ⁅X,Y⁆ = 0) (ht : ∀ T, f (C.compactCartanIntoLevi T) = ζ T) :
    letI := τ.action
    let d := RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ)
    (∀ X, f (C.compactLeviLieEquiv X) = 0 → ∀ v, d X v = 0) ∧
      (∀ T, ∀ v, d (C.tangent T) v = ζ T • v) := by
  letI := τ.action
  let J := AlgebraicGroupLieAlgebra ℂ B
  let V := Fin τ.dim → ℂ
  let d := RationalComodule.lieAction (B := B) V
  let e := C.compactLeviLieEquiv
  letI : FiniteDimensional ℂ J := Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.injective
  letI : Nontrivial V := τ.simple.1
  letI : LieRingModule J V := LieRingModule.compLieHom V d
  letI : LieModule ℂ J V := LieModule.compLieHom V d
  letI : LieModule.IsIrreducible ℂ J V :=
    RationalComodule.lieIrreducible_of_simple_of_connected C.leviPoints C.leviConnected τ.simple
  have hk : ∀ X : J, f (e X) = 0 → ∀ v : V, d X v = 0 :=
    C.leviType_ideal_trivial τ ζ hζ (characterKernel f hf) (fun T h ↦ (ht T).symm.trans h)
  refine ⟨hk,?_⟩
  obtain ⟨v,hv,hc,_⟩ := hζ
  intro T
  apply scalar_of_commuting (C.tangent T) (ζ T) v hv (hc T)
  intro Y w
  exact hk ⁅C.tangent T,Y⁆ (by rw [e.map_lie,hf]) w

end ClassicalFPP.BottomLayerCartan
