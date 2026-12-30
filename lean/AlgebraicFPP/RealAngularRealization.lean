import AlgebraicFPP.RealDiagonalSpectrum
import AlgebraicFPP.RealSelected
import AlgebraicFPP.AngularRealization

/-! Realization of the real spectral lists at the parameter
attached to the chosen lowest compact type. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
variable (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hN : N = 2*n + odd.toNat) (hm : Rows.Admissible N μ)

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (K : CompactRealization A₀)
  (hP : P.AdjointDefinedOverReal) (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  (X : HC.{0} (ambient P ha)) (hX : Simple X) {τ : CompactType A₀}
  (hτ : D.IsLowest (Representations.coaction (P := P.pairCoordinates) (R := ambientPresentation P ha) X.obj) τ)
  (hν : D.IsHighestWeight τ (weight C.q (planeRow hN μ)))
  (η : C.fullCartan.DominantRealParameter)

/-- The grading and the selected parameter determine the realization
for each fixed list of inducing exponents. -/
theorem realized_at_parameter
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    {hu : SymmetricExponents (realDegrees μ) u}
    (F : Angular P C.fullCartan (realLists hN hm hu).data)
    (hg : F.H₀ = C.grading (planeRow hN μ))
    (he : letI := ambientPresentation P ha
      F.parameter = C.selectedParameter hD hn hN hm ha K hP hk X hX hτ hν η (ABPTV.theorem23 P)) :
    Angular.Realized D ha X F := by
  classical
  letI := ambientPresentation P ha
  by_cases hpos : ∃ i, 1 < planeRow hN μ i
  · rw [selectedParameter,dif_pos hpos] at he
    let Q := C.parabolic hD hn (planeRow_antitone hN hm) hpos
    letI := restrictedPresentation Q (K.reductiveLevis hP Q)
    let T := (C.chambers hD hn (planeRow_antitone hN hm) hpos).bottom hD hk hP
    let I := C.bottomInput hD hn (planeRow_antitone hN hm) hpos T (planeRow_nonneg hN μ) hX hτ hν
    exact Angular.Realized.proper T hg ⟨I,he⟩
  · rw [selectedParameter,dif_neg hpos] at he
    have hv : ∀ i, planeRow hN μ i ≤ 1 := fun i ↦ le_of_not_gt (fun hi ↦ hpos ⟨i,hi⟩)
    exact Angular.Realized.central (flat_iff.mpr hv) (by rw [he]; exact hχ)

/-- The spectral and signature comparisons use the very same exponents. -/
theorem realized_of_selected_spectrum
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hu : SymmetricExponents (realDegrees μ) u)
    (hv : letI := ambientPresentation P ha
      C.HasSpectrum hN hm u
        (C.selectedParameter hD hn hN hm ha K hP hk X hX hτ hν η (ABPTV.theorem23 P))) :
    ∃ F : Angular P C.fullCartan (realLists hN hm hu).data, Angular.Realized D ha X F := by
  letI := ambientPresentation P ha
  obtain ⟨F,hg,he⟩ := C.angular_at_spectrum hD hn hN hm hu hv
  exact ⟨F,C.realized_at_parameter hD hn hN hm ha K hP hk X hX hτ hν η hχ (hu := hu) F hg he⟩

/-- The angular classification is used only to match the two columns of
the selected parameter. The central and proper cases then give the same
realization statement. -/
theorem angular_realized
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hmatch : letI := ambientPresentation P ha
      C.matching hN hm (C.selectedParameter hD hn hN hm ha K hP hk X hX hτ hν η (ABPTV.theorem23 P))) :
    ∃ u, ∃ hu : SymmetricExponents (realDegrees μ) u,
      ∃ F : Angular P C.fullCartan (realLists hN hm hu).data, Angular.Realized D ha X F := by
  classical
  letI := ambientPresentation P ha
  have hc := C.selectedParameter_character hD hn hN hm ha K hP hk X hX hτ hν η (ABPTV.theorem23 P) hχ
  obtain ⟨u,hu,F,hg,he⟩ := C.angular_of_matching hD hn hN hm _ η hc hmatch
  exact ⟨u,hu,F,C.realized_at_parameter hD hn hN hm ha K hP hk X hX hτ hν η hχ (hu := hu) F hg he⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
