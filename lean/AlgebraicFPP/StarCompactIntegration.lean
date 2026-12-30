import SharedGK.Modules.Basic
import AlgebraicFPP.StarDefiningAction
import AlgebraicFPP.IntegrableLieSubmodules
import AlgebraicFPP.CompactIntegration

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Representations SectionSix CompactWeightData Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

local notation "V₀" => Fin n → ℂ
local notation "e₀" => Pi.basisFun ℂ (Fin n)
local notation "opp" => opposite (n := n)

open ABPTV.InvariantDifferentials
open private ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns
  ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_at
  ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_intertwines
  from AlgebraicFPP.IntegrationByMinors

local notation "I₀" => Fin n ⊕ Fin n
local notation "j₀" => (⟨Sum.inl,Sum.inl_injective⟩ : Fin n ↪ (I₀))
local notation "f₀" => ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns (j₀)

open private ClassicalFPP.SectionEight.StarCoordinates.upper_embedding_injective
  from AlgebraicFPP.StarDefiningAction

include hA in
/-- Restriction of the integrated orthogonal representation to the compact
invariant maximal isotropic subspace. -/
theorem exists_upper_action_of_axis (hK : ∀ e : (B), e * e = e → e = 0 ∨ e = 1)
    (hI : ∃ d : TauCeti.Comodule ℂ (B) ((I₀) → ℂ), letI := d
      ∀ t, lieAction ((I₀) → ℂ) t = C.axisRepresentation (P.inclusion t)) :
    ∃ c : TauCeti.Comodule ℂ (B) (V₀),
      ∀ X, P.compactRationalAction c X = (C.upperBlock X).toLin' := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (B)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let j := P.compactTangentEquiv.symm.toLieHom
  let ρ := C.axisRepresentation.comp P.k.incl
  letI : LieRingModule P.k ((I₀) → ℂ) := LieRingModule.compLieHom ((I₀) → ℂ) ρ
  letI : LieModule ℂ P.k ((I₀) → ℂ) := LieModule.compLieHom ((I₀) → ℂ) ρ
  letI : LieRingModule P.k (V₀) := LieRingModule.compLieHom (V₀) C.upperAction
  letI : LieModule ℂ P.k (V₀) := LieModule.compLieHom (V₀) C.upperAction
  have hr : RationalOn j ((I₀) → ℂ) := by
    obtain ⟨c,hc⟩ := hI
    letI := c
    refine ⟨c,fun t v ↦ ?_⟩
    have he : P.inclusion t = (j t).val := by
      change P.inclusion t = (P.compactTangentEquiv.symm t).val
      simpa only [P.compactTangentEquiv.apply_symm_apply] using
        P.compactTangentEquiv_inclusion (P.compactTangentEquiv.symm t)
    rw [hc,he]
    rfl
  obtain ⟨c,hc⟩ := rationalOn_embedding j hA hK (f₀)
    ClassicalFPP.SectionEight.StarCoordinates.upper_embedding_injective
    (fun t v ↦ C.upper_equivariant (j t) v) hr
  letI := c
  refine ⟨c,fun X ↦ LinearMap.ext fun v ↦ ?_⟩
  have he := hc (P.compactTangentEquiv X) v
  rw [show j (P.compactTangentEquiv X) = X from
    P.compactTangentEquiv.symm_apply_apply X] at he
  exact he

include hA in
theorem exists_upper_action (hK : ∀ e : (B), e * e = e → e = 0 ∨ e = 1)
    (hI : IntegratesFinite P) :
    ∃ c : TauCeti.Comodule ℂ (B) (V₀),
      ∀ X, P.compactRationalAction c X = (C.upperBlock X).toLin' :=
  C.exists_upper_action_of_axis hA hK (hI _ C.axisRepresentation)

end ClassicalFPP.SectionEight.StarCoordinates
