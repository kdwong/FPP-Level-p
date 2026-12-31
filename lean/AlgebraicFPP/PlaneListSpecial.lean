import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneListFrame
import AlgebraicFPP.ConnectedImageRestriction
import AlgebraicFPP.PlaneAlongDerivative

/-! A special point on a sublist belongs to the connected simultaneous lift on the full list. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PairedLines
open SectionSeven.PlaneTensor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r n : ℕ} (b : Fin n ↪ Fin r)
local notation "s" => Fin n × Bool
local notation "t" => Fin r × Bool
local notation "π₀" => positiveList b
local notation "U" => cols (π₀) 1


variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J}
    (S : Signed R Q 1)
local notation "e₀" => Function.Embedding.refl (Fin r)
local notation "P" => (S.onList (e₀)).pair
local notation "V" => (S.onList b).pair


open RationalComodule PlaneRotation
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))

theorem special_sublist (hi : Function.Injective (deriv c)) (hk : ∀ D, (deriv c D)ᵀ = -deriv c D)
    (full : (P).Simultaneous c)
    (w : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (h : (V).SpecialPoint c w) :
    (P).SpecialPoint c w := by
  cases full with
  | @of_group H _ _ _ _ K hH v hv f hf im ht he =>
    letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
      FiniteDimensional.of_injective (PlaneRotation.deriv c).toLinearMap hi
    cases h with
    | @of_lift B _ _ _ L hc u hu d hd he' p hp =>
      letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :=
        FiniteDimensional.of_injective (coordinateTangentMap u).toLinearMap
          (SectionFour.coordinateTangentMap_injective_of_surjective u hu)
      have lift (D) : ∃ E, coordinateTangentMap v E = coordinateTangentMap u D := by
        have hx := (V).derivative_of_along L.algebraicPoints
          (corestrictRationalComodule u.toCoalgHom c) d (fun z ↦ by rw [array_pull,he']) D
        rw [deriv_pull,← list_spread b S] at hx
        have hy : (expandBlock b (deriv d D))ᵀ = -(expandBlock b (deriv d D)) := by
          apply (P).spread_faithful
          rw [←(P).spread_transpose,←hx,hk,hx]
          simp only [PairedFrame.spread,Matrix.mul_neg,Matrix.neg_mul,neg_add]
        obtain ⟨E,hE⟩ := (im _).mpr hy
        exact ⟨E,hi ((ht E).trans (by rw [hE];exact hx.symm))⟩
      obtain ⟨a,ha⟩ := CompactFactor.factor_of_tangent_image v hv u L.algebraicPoints hc lift
      exact .of_lift K hH v hv f hf he (pointPullback a p) (by
        change pointPullback (F := ℂ) (a.comp v) p = w
        rw [ha,hp])

#print axioms special_sublist
end ClassicalFPP.OrdinaryGrading.PairedLines
