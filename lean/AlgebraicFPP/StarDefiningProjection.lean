import SharedGK.Modules.Basic
import AlgebraicFPP.StarKernelSquare
import AlgebraicFPP.StarCompactIntegration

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
include hA in
/-- For a compact group carrying the defining orthogonal action,
the doubled diagonal torus suffices for the defining projection. -/
theorem exists_defining_projection_of_axis
    (hK : ∀ e : (B), e * e = e → e = 0 ∨ e = 1)
    (hred : IsLinearlyReductive.{0} (B)) (hD : D.HasKillingNorm)
    (T : CompactTorusMap D C.axes 2)
    (hI : ∃ d : TauCeti.Comodule ℂ (B) ((Fin n ⊕ Fin n) → ℂ), letI := d
      ∀ t, lieAction ((Fin n ⊕ Fin n) → ℂ) t = C.axisRepresentation (P.inclusion t)) :
    Nonempty (DefiningProjection P C.phi) := by
  obtain ⟨c,hc⟩ := C.exists_upper_action_of_axis hA hK hI
  refine ⟨c,?_,C.kernel_square hA hK hred hD T c hc⟩
  letI := c
  intro t i j
  obtain ⟨X,rfl⟩ := P.compactTangentEquiv.surjective t
  change P.compactRationalAction c X ((e₀) j) i = _
  change _ = (C.phi (P.inclusion (P.compactTangentEquiv X))).val (.inl i) (.inl j)
  rw [hc,P.compactTangentEquiv_inclusion,Pi.basisFun_apply,Matrix.toLin'_apply,
    Matrix.mulVec_single_one]
  rfl

include hA in
theorem exists_defining_projection
    (hK : ∀ e : (B), e * e = e → e = 0 ∨ e = 1)
    (hred : IsLinearlyReductive.{0} (B)) (hD : D.HasKillingNorm)
    (T : CompactTorusMap D C.axes 2) (hI : IntegratesFinite P) :
    Nonempty (DefiningProjection P C.phi) :=
  C.exists_defining_projection_of_axis hA hK hred hD T (hI _ C.axisRepresentation)

end ClassicalFPP.SectionEight.StarCoordinates
