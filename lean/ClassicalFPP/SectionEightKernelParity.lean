import ClassicalFPP.SectionEightKernelDetectingWeights

/-! The full compact weight parity determines the character of the covering kernel. -/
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

include hA hK hD in
/-- At a nonidentity point in the kernel an integral highest weight
gives the trivial character and a half-integral highest weight gives
the sign character. Coordinates in $m$ are doubled. -/
theorem kernel_action_of_parity (hn : 2 ≤ n)
    (hred : IsLinearlyReductive.{0} (A₁))
    (k : WithConv ((A₁) →ₐ[ℂ] ℂ)) (hk : pointRepresentation p.action k = 1)
    (hne : k ≠ 1)
    {δ : CompactType A} {m : Fin n → ℤ} {t : ℤ}
    (hδ : D.IsHighestWeight δ (C.weight m))
    (hm : Antitone m) (he : ∀ i, m i % 2 = t % 2) (v : Fin δ.dim → ℂ) :
    atPoint k.ofConv δ.action v = (if t % 2 = 0 then (1:ℂ) else -1) • v := by
  letI := p.action
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A₁)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have hconj := conjugate_eq_of_point_kernel p.action (C.projection_differential_injective p) k hk
  obtain ⟨z,hz⟩ := scalar_of_conjugate_eq hA hK k hconj δ.action δ.simple
  have hw : D.PointWeight hA k.ofConv (C.weight m) z := by
    refine ⟨P.compactTypeGKModule hA δ,
      inferInstanceAs (FiniteDimensional ℂ (Fin δ.dim → ℂ)),?_,
      (P.compactTypeGKModule_highest_iff hA D δ _).mp hδ⟩
    rw [CartanPair.compactTypeGKModule,P.compactRationalModule_coaction]
    exact hz
  obtain ⟨ν,hν,hν'⟩ := C.integral_part_at_kernel p hA hD k hk hm he hw
  rw [hz]
  by_cases h : t % 2 = 0
  · have hu : C.weight (fun _ ↦ 0) = 0 := by
      apply C.axes.ext
      intro j
      rw [C.weight_axes]
      simp
    rw [h,hu,add_zero] at hν'
    rw [if_pos h,PointWeight.unique D hA hK hD hν' hν]
  rw [if_neg h]
  rw [show t % 2 = 1 by omega] at hν'
  obtain ⟨ξ₀,w,hw',hη,hη'⟩ := C.kernel_detecting_weights p hA hK hD hn hred k hk hne
  have hz₁ : z ≠ 1 := by
    have h₁ := PointWeight.add D hA hν hη'
    have h₂ := PointWeight.add D hA hη hν'
    rw [add_left_comm,one_mul] at h₁
    rw [one_mul] at h₂
    exact fun e ↦ hw' ((PointWeight.unique D hA hK hD h₁ h₂).trans e)
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  obtain ⟨u,hu⟩ := exists_ne (0 : Fin δ.dim → ℂ)
  have hsq : atPoint (k ^ 2).ofConv δ.action u = (1:ℂ) • u := by
    rw [p.kernel k hk,atPoint_convOne,one_smul]
  rw [pow_two,atPoint_convMul,hz,hz,smul_smul] at hsq
  have hz₂ : z ^ 2 = 1 := (pow_two z).trans (smul_left_injective ℂ hu hsq)
  rw [(sq_eq_one_iff.mp hz₂).resolve_left hz₁]

end StarCoordinates

end ClassicalFPP.SectionEight
