import ClassicalFPP.SectionEightKernelIntegralPart
import AlgebraicFPP.CompactKernelScalars
import AlgebraicFPP.CompactPointSeparation

/-! Detection of the nontrivial kernel by adjacent highest weights. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open RationalComodule Representations CompactWeightData WithConv
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} [P.pairCoordinates.Presentation]
namespace StarCoordinates
variable (C : StarCoordinates D n) (p : DefiningProjection P C.phi)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
  (hD : D.HasKillingNorm)
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "Λ" => Module.Dual ℂ D.h

include hK hD in
/-- A nonidentity element in the projection kernel is detected by
two highest weights differing by half the determinant weight. -/
theorem kernel_detecting_weights (hn : 2 ≤ n)
    (hred : IsLinearlyReductive.{0} (A₁))
    (k : WithConv ((A₁) →ₐ[ℂ] ℂ)) (hk : pointRepresentation p.action k = 1)
    (hne : k ≠ 1) :
    ∃ (ν : Λ) (z : ℂ), z ≠ 1 ∧ D.PointWeight hA k.ofConv ν 1 ∧
      D.PointWeight hA k.ofConv (ν + C.weight (fun _ ↦ 1)) z := by
  letI := p.action
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A₁)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have hconj := conjugate_eq_of_point_kernel p.action (C.projection_differential_injective p) k hk
  by_contra h
  apply hne
  apply point_one_of_compact_types hred
  intro δ v
  obtain ⟨z,hz⟩ := scalar_of_conjugate_eq hA hK k hconj δ.action δ.simple
  rw [hz]
  by_cases h₀ : z = 1
  · rw [h₀,one_smul]
  exfalso
  obtain ⟨μ,hμ⟩ := D.exists_highestWeight δ
  obtain ⟨m,hm,hpar,rfl⟩ := C.highest_weight_of_projection p hD hμ
  have hw : D.PointWeight hA k.ofConv (C.weight m) z := by
    refine ⟨P.compactTypeGKModule hA δ,
      inferInstanceAs (FiniteDimensional ℂ (Fin δ.dim → ℂ)),?_,
      (P.compactTypeGKModule_highest_iff hA D δ _).mp hμ⟩
    rw [CartanPair.compactTypeGKModule,P.compactRationalModule_coaction]
    exact hz
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨ν,hν,hν'⟩ := C.integral_part_at_kernel p hA hD k hk hm (fun j ↦ hpar j i) hw
  rcases show m i % 2 = 0 ∨ m i % 2 = 1 by omega with he|he
  · have hu : C.weight (fun _ ↦ 0) = 0 := by
      apply C.axes.ext
      intro j
      rw [C.weight_axes]
      simp
    rw [he,hu,add_zero] at hν'
    exact h₀ (PointWeight.unique D hA hK hD hν' hν)
  rw [he] at hν'
  exact h ⟨ν,z,h₀,hν,hν'⟩

end StarCoordinates

end ClassicalFPP.SectionEight
