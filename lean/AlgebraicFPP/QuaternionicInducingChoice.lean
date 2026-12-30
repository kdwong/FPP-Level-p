import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicInducingSpectrum
import AlgebraicFPP.QuaternionicProperSpectrum
import AlgebraicFPP.QuaternionicScalarSpectrum
import AlgebraicFPP.AngularParameterChoice

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
variable (hD : D.HasKillingNorm) {μ : Fin n → ℕ} (hm : Antitone μ)

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (K : CompactRealization A₀)
  (hP : P.AdjointDefinedOverReal) (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  (X : HC.{0} (ambient P ha)) (hX : Simple X) {τ : CompactType A₀}
  (hτ : D.IsLowest (Representations.coaction (P := P.pairCoordinates) (R := ambientPresentation P ha) X.obj) τ)
  (hν : D.IsHighestWeight τ (weight C.q (row μ)))
  (η : C.fullCartan.DominantRealParameter)

variable (h23 : letI := ambientPresentation P ha
    Theorem23Statement P)

/-- The exponents furnished by the original inducing character give
the same block spectra for the intrinsic selected parameter. -/
theorem selected_spectrum_of_inducing {u : Fin n → ℝ}
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (h : C.HasInducingSpectrum hD hm ha K hP hk X u) :
    C.HasSpectrum μ u (C.selectedParameter hD hm ha K hP hk X hX hτ hν η h23) := by
  classical
  letI := ambientPresentation P ha
  unfold HasInducingSpectrum at h
  obtain ⟨ξ,hv,H⟩ := h
  unfold selectedParameter
  split
  · rename_i hp
    rw [dif_pos hp] at H
    let Q := C.parabolic hD hm hp
    letI := restrictedPresentation Q (K.reductiveLevis hP Q)
    let T := (C.chambers hD hm hp).bottom hD hk hP
    let I := C.bottomInput hD hm hp T hX hτ hν
    let Z := I.selectedLevi h23
    letI : Nontrivial Z.inducing.V := Z.irreducible.1
    refine C.spectrum_of_proper_character hD hm hp Z.inducing
      (T.selected_fine_character I h23) ?_ hv
    exact T.selected_character_of_inducing I h23 H
  · rename_i hp
    rw [dif_neg hp] at H
    refine C.spectrum_of_zero_row (not_ne_iff.mp hp) ?_ hv
    obtain ⟨x,hx⟩ := @exists_ne X.obj.V
      ((inCoordinates_simple (ambientPresentation P ha) X).mp hX).1 0
    apply AlgHom.ext
    intro b
    exact smul_left_injective ℂ hx ((hχ b x).symm.trans (H b x))

end Matrices
end TypeC
end ClassicalFPP.SectionNine
