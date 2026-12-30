import AlgebraicFPP.IntegralDirectionsInCoordinates
import SharedGK.Modules.Basic
import AlgebraicFPP.SpinDiagonalRestriction
import AlgebraicFPP.IntegralCartanAxes

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionSeven

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {Q : CartanPair A g}

theorem spin_torus_of_integral_coordinates :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    ∀ (E : (𝔤) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)),
    (∀ t, E (P.inclusion t) = Q.inclusion t) →
    ∀ (D : CompactWeightData Q) (b : Module.Basis I ℂ D.h) (o : I)
      (C : PositiveCartan (ℂ ⊗[ℝ] g)) (X : I → C.h),
    (∀ i, (X i).val = (b i).val.val) →
    (∀ i, i ≠ o → IntegralAxis C.h C.positiveElement (X i - X o)) →
    IntegralAxis C.h C.positiveElement ((2 : ℂ) • X o) →
      Nonempty (SpinTorus D b) := by
  letI := H.simple
  intro P h E hE D b o C X he hm hp
  have hdir (i : I ⊕ Unit) :
      (spinDirections X o i).val = (1 : ℂ) • (spinDirections b o i).val.val := by
    rw [one_smul]
    cases i with
    | inl i =>
      change (X i).val - (X o).val = (b i).val.val - (b o).val.val
      rw [he,he]
    | inr _ =>
      change (2 : ℂ) • (X o).val = (2 : ℂ) • (b o).val.val
      rw [he]
  have hint (i : I ⊕ Unit) : IntegralAxis C.h C.positiveElement (spinDirections X o i) := by
    cases i with
    | inr _ => exact hp
    | inl i =>
      by_cases hi : i = o
      · subst i
        change IntegralAxis C.h C.positiveElement (X o - X o)
        intro μ _
        exact ⟨0,by simp⟩
      · exact hm i hi
  let Y := fun i ↦ Q.compactTangentEquiv (spinDirections b o i).val
  obtain ⟨s,hs⟩ := torus_of_integral_coordinates (H := H) h E Y C (spinDirections X o)
    (fun i ↦ by rw [hE,show Y i = Q.compactTangentEquiv (spinDirections b o i).val from rfl,
      Q.compactTangentEquiv_inclusion,hdir,one_smul]) hint
  exact ⟨spin_of_directions D b o s hs⟩

theorem spin_torus_of_integral_axes :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∀ (D : CompactWeightData P) (b : Module.Basis I ℂ D.h) (o : I)
      (C : PositiveCartan 𝔤) (X : I → C.h),
    (∀ i, (X i).val = (b i).val.val) →
    (∀ i, i ≠ o → IntegralAxis C.h C.positiveElement (X i - X o)) →
    IntegralAxis C.h C.positiveElement ((2 : ℂ) • X o) →
      Nonempty (SpinTorus D b) := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  intro D b o C X he hm hp
  exact spin_torus_of_integral_coordinates (Q := P) (H := H) h LieEquiv.refl
    (fun _ ↦ rfl) D b o C X he hm hp

end InvariantDifferentials
end ABPTV
end ClassicalFPP
