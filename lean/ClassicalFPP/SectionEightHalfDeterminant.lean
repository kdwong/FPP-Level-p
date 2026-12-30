import ClassicalFPP.SectionEightKernelDetectingWeights
import ClassicalFPP.SectionEightDeterminantSquareCriterion
import AlgebraicFPP.CompactCharacterDifference

/-! The square root of the determinant on the compact double cover. -/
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

/-- The differential of the determinant to exponent $u$ on the
compact part vanishes on commutators. -/
def determinantLieCharacter (u : ℂ) : AlgebraicGroupLieAlgebra ℂ (A₁) →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := (C.determinantTrace u).comp P.inclusion.toLinearMap
  map_lie' := by
    intro X Y
    change C.determinantTrace u (P.inclusion ⁅X,Y⁆) = ⁅_,_⁆
    rw [Ring.lie_def,mul_comm,sub_self]
    obtain ⟨x,rfl⟩ := P.compactTangentEquiv.surjective X
    obtain ⟨y,rfl⟩ := P.compactTangentEquiv.surjective Y
    change C.determinantTrace u (P.inclusion ⁅P.compactTangentEquiv x,
      P.compactTangentEquiv y⁆) = 0
    rw [← P.compactTangentEquiv.map_lie,P.compactTangentEquiv_inclusion]
    exact C.determinant_bracket u x y

include hA hK hD in
/-- On the connected covering group a nonidentity element of the
kernel forces the half determinant to be a rational character. -/
theorem half_determinant_of_kernel (hn : 2 ≤ n)
    (hred : IsLinearlyReductive.{0} (A₁))
    (k : WithConv ((A₁) →ₐ[ℂ] ℂ)) (hk : pointRepresentation p.action k = 1)
    (hne : k ≠ 1) :
    ∃ η : GroupLike ℂ (A₁), η ^ (2:ℕ) = C.compactDeterminant p := by
  obtain ⟨ν,z,_,hν,hν'⟩ := C.kernel_detecting_weights p hA hK hD hn hred k hk hne
  obtain ⟨δ,hδ,_⟩ := PointWeight.simple D hA hν
  obtain ⟨τ,hτ,_⟩ := PointWeight.simple D hA hν'
  let u : ℂ := ((1:ℤ):ℂ)/2
  have hℓ (H : D.h) : ν H + C.determinantLieCharacter u (P.compactTangentEquiv H.val) =
      (ν + C.weight (fun _ ↦ 1)) H := by
    change ν H + C.determinantTrace u (P.inclusion (P.compactTangentEquiv H.val)) = _
    rw [P.compactTangentEquiv_inclusion,C.determinant_diagonal,LinearMap.add_apply,
      (determinant_longest hn (show -1 ≤ (1:ℤ) ∧ (1:ℤ) ≤ 1 by norm_num)).toRetains.weight_trace C]
  obtain ⟨η,hη⟩ := D.character_of_highest_difference hD hA hK hδ hτ
    (C.determinantLieCharacter u) hℓ
  have he := (C.determinant_square_iff (t := 1) p hA hK η).mpr (fun Z ↦ (hη Z).symm)
  exact ⟨η,by simpa only [zpow_one] using he⟩

end StarCoordinates

end ClassicalFPP.SectionEight
