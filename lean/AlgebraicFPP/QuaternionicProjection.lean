import AlgebraicFPP.QuaternionicParameter
import AlgebraicFPP.QuaternionicParabolic
import ClassicalFPP.CompactBottomCartan

/-! On the quaternionic Cartan the shifted weight already belongs to the
closed dominant chamber. Its orthogonal projection therefore fixes it. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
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

variable (hD : D.HasKillingNorm) {μ : Fin n → ℕ} (hm : Antitone μ) (hne : μ ≠ 0)
variable (T : BottomLayerCartan (B := compactGradingStabilizer P (C.grading μ).val) D
  (C.parabolic hD hm hne))

theorem compact_inclusion : T.includeCompact = C.diagonalInclusion := by
  ext X : 1
  exact Subtype.ext (T.include_eq X)

theorem dominant_weight {v : Fin n → ℝ} (hv : Antitone v) (hp : ∀ i, 0 ≤ v i) :
    T.Dominant (fun _ ↦ True) (weight C.q v) := by
  refine ⟨C.real_weight hD v, ?_⟩
  intro a _ ha
  unfold BottomLayerCartan.root
  rw [C.compact_inclusion hD hm hne T]
  exact C.nonnegative_restriction hv hp a ha

theorem isLambdaA :
    T.IsLambdaA (weight C.q (row μ)) (weight C.q (shiftedRow μ)) := by
  constructor
  · rw [C.compact_shift]
    exact C.dominant_weight hD hm hne T (shiftedCompactRow_antitone μ hm)
      (shiftedCompactRow_nonneg μ)
  have hs : weight C.q (row μ) + 2 • D.rho - T.rho (fun _ ↦ True) =
      weight C.q (shiftedRow μ) := by
    unfold BottomLayerCartan.rho BottomLayerCartan.root
    rw [C.compact_inclusion hD hm hne T]
    refine Eq.trans ?_ (C.parameter_shift μ)
    apply congrArg (fun v ↦ weight C.q (row μ) + 2 • D.rho - v)
    apply congrArg (fun v : Module.Dual ℂ D.h ↦ (1 / 2 : ℂ) • v)
    apply Finset.sum_congr
    · ext a
      simp only [Finset.mem_filter]
      rfl
    · intro a _
      rfl
  rw [hs]
  refine ⟨C.dominant_weight hD hm hne T (shiftedRow_antitone μ hm)
    (fun i ↦ (shiftedRow_pos μ i).le), ?_⟩
  intro η _
  rw [sub_self, map_zero]
  by_cases he : weight C.q (shiftedRow μ) - η = 0
  · simp [he]
  exact (D.positive _ he).le

theorem contains_parameter :
    T.ContainsLambdaAParabolic (weight C.q (shiftedRow μ)) := by
  intro a ha
  unfold BottomLayerCartan.root at ha
  rw [C.compact_inclusion hD hm hne T] at ha
  exact C.parameter_contains μ a ha


end Matrices
end TypeC
end ClassicalFPP.SectionNine
