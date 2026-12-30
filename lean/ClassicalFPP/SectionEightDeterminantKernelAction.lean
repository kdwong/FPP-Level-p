import ClassicalFPP.SectionEightKernelParity
import ClassicalFPP.SectionEightDeterminantParity

/-! The central character of the determinant constituent on the covering kernel. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open RationalComodule WithConv ABPTV Langlands.HarishChandra CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} [R : P.pairCoordinates.Presentation]
namespace StarCoordinates
variable (C : StarCoordinates D n) (p : DefiningProjection P C.phi)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
  (hD : D.HasKillingNorm)
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "Λ" => Module.Dual ℂ D.h

variable {X : HC.{0} R.pair} {μ : CompactType A} {t : ℤ}
local notation "Y" => inCoordinates R X

include hK hD in
/-- The nonidentity element of the covering kernel acts on the
entire simple module by the same scalar as on its determinant line. -/
theorem determinant_kernel_action (hn : 2 ≤ n)
    (hred : IsLinearlyReductive.{0} (A₁))
    (hX : Simple X) (ho : μ.Occurs (Y).coaction)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t)))
    (k : WithConv ((A₁) →ₐ[ℂ] ℂ)) (hk : pointRepresentation p.action k = 1)
    (hne : k ≠ 1) (v : X.obj.V) :
    atPoint k.ofConv (Y).coaction v = (if t % 2 = 0 then (1:ℂ) else -1) • v := by
  letI := (Y).coaction
  let c := if t % 2 = 0 then (1:ℂ) else -1
  let f := atPoint k.ofConv (Y).coaction - c • (LinearMap.id : Module.End ℂ X.obj.V)
  have htop : (⊤ : Submodule ℂ X.obj.V) ≤ LinearMap.ker f := by
    rw [← CompactType.iSup_isotypic_eq_top (Y).coaction hred]
    refine iSup_le fun τ ↦ ?_
    by_cases hτ : τ.Occurs (Y).coaction
    · obtain ⟨ν,hν⟩ := D.exists_highestWeight τ
      obtain ⟨m,hm,he,rfl⟩ := C.determinant_parity hD hK hX ho hw hτ hν
      letI := τ.action
      refine iSup_le fun i ↦ ?_
      rintro _ ⟨u,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply sub_eq_zero.mpr
      change atPoint k.ofConv (Y).coaction (i.toLinearMap u) = c • i.toLinearMap u
      rw [atPoint_natural k.ofConv i.toLinearMap i.2 u,
        C.kernel_action_of_parity p R.separates hK hD hn hred k hk hne hν hm he u,map_smul]
    rw [τ.isotypic_eq_bot_of_absent _ hτ]
    exact bot_le
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (htop (show v ∈ (⊤ : Submodule ℂ X.obj.V) from Submodule.mem_top)))

end StarCoordinates

end ClassicalFPP.SectionEight
