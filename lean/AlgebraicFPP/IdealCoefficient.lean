import AlgebraicFPP.LeviTypeIdeal
import AlgebraicFPP.SimpleCoefficient
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.ConnectedLieSubspaces

/-! Coefficients killed on both sides by a compact ideal. -/

noncomputable section

open Langlands.HarishChandra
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

theorem levi_ideal_coefficient (Y : Representations.{u} Q.leviPair)
    (τ : LeviCompactType B) (ho : τ.Occurs Y.coaction) (ζ : C.Weight)
    (hζ : C.IsLeviHighestWeight τ ζ) (A : LieIdeal ℂ (L))
    (hA : ∀ T : D.h, C.compactCartanIntoLevi T ∈ A → ζ T = 0) :
    ∃ (v : Y.V) (p : Y.V →ₗ[ℂ] (Fin τ.dim → ℂ)), p v ≠ 0 ∧
      ∀ Z : Q.l, ∀ X : L, X.val.val = Z.val → X ∈ A →
        Y.action Z v = 0 ∧ ∀ w, p (Y.action Z w) = 0 := by
  letI := τ.action
  obtain ⟨v,p,hv,h⟩ := RationalComodule.compact_coefficient Y τ.action τ.simple ho
  refine ⟨v,p,hv,?_⟩
  intro Z X he hx
  obtain ⟨T,rfl⟩ := C.compactLeviLieEquiv.surjective X
  have ht : Q.leviPair.inclusion T = Z := by
    apply Subtype.ext
    change (Q.l.incl.comp Q.leviPair.inclusion) T = Z.val
    rw [Q.levi_inclusion,← C.compactLeviLieEquiv_ambient]
    exact he
  rw [← ht]
  exact h T (C.leviType_ideal_trivial τ ζ hζ A hA T hx)

include C in
theorem ambient_ideal_coefficient (Y : Representations.{u} P.pairCoordinates)
    (τ : CompactType A₀) (ho : τ.Occurs Y.coaction) (ζ : Module.Dual ℂ D.h)
    (hζ : D.IsHighestWeight τ ζ) (A : LieIdeal ℂ P.k)
    (hA : ∀ T : D.h, T.val ∈ A → ζ T = 0) :
    ∃ (v : Y.V) (p : Y.V →ₗ[ℂ] (Fin τ.dim → ℂ)), p v ≠ 0 ∧
      ∀ X : P.k, X ∈ A → Y.action X.val v = 0 ∧ ∀ w, p (Y.action X.val w) = 0 := by
  letI := τ.action
  let a : P.k →ₗ⁅ℂ⁆ Module.End ℂ (Fin τ.dim → ℂ) := P.compactRationalAction τ.action
  letI : LieRingModule P.k (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ a
  letI : LieModule ℂ P.k (Fin τ.dim → ℂ) := LieModule.compLieHom _ a
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI : LieModule.IsIrreducible ℂ P.k (Fin τ.dim → ℂ) :=
    (P.compactTypeGKModule C.ambientPoints τ).lieIrreducible_of_connected C.ambientPoints
      C.ambientConnected (P.compactTypeGKModule_irreducible C.ambientPoints τ)
  obtain ⟨u,hu,hc,hn⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D τ ζ).mp hζ
  have hall := C.compact_ideal_kills (LieEquiv.refl : P.k ≃ₗ⁅ℂ⁆ P.k).toLieHom Function.injective_id
    D.h.incl (fun _ ↦ rfl) ζ u hu hc (fun X hx ↦ hn ⟨X,hx⟩) A hA
  obtain ⟨v,p,hv,h⟩ := RationalComodule.compact_coefficient Y τ.action τ.simple ho
  refine ⟨v,p,hv,?_⟩
  intro X hx
  have ht : P.pairCoordinates.inclusion (P.compactTangentEquiv X) = X.val :=
    P.compactTangentEquiv_inclusion X
  rw [← ht]
  exact h _ (hall X hx)

end ClassicalFPP.BottomLayerCartan
