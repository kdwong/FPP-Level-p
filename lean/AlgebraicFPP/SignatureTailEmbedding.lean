import AlgebraicFPP.SignatureKernelEmbedding
import AlgebraicFPP.SignatureKernelCut
import AlgebraicFPP.OrthogonalTailZero
import AlgebraicFPP.OrthogonalPlaneSigns

/-! The retained orthogonal summand in the original signed coordinates. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

open SectionSeven
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "g₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "S₀" => Set.range (j₀)
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "θ₁" => signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "U" => block (φ) (S₀) (X₀)

theorem signature_tail_kernel
    (s : PlaneSigns a b ε δ)
    (hx : ∀ i, s.basis (basis₀) (.inl i) C.compactGrading = 0 ↔ a - r ≤ i.val)
    (hy : ∀ i, s.basis (basis₀) (.inr i) C.compactGrading = 0 ↔ b - t ≤ i.val) :
    ∀ i, (d₀) i = 0 ↔ i ∈ S₀ := by
  have hh (i : Fin a ⊕ Fin b) :
      s.basis (basis₀) i C.compactGrading = 0 ↔ (basis₀) i C.compactGrading = 0 := by
    rw [PlaneSigns.apply,Units.smul_def,smul_eq_mul,mul_eq_zero]
    exact or_iff_right (Units.ne_zero _)
  exact tailAxes_zero hr ht (x := fun i ↦ (basis₀) i C.compactGrading)
    (fun i ↦ (hh _).symm.trans (hx i)) (fun i ↦ (hh _).symm.trans (hy i))

theorem signature_tail_embedding
    [Nonempty (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))]
    (hz : ∀ i, (d₀) i = 0 ↔ i ∈ S₀) :
    ∃ e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U),
      (∀ x, (e (complexificationLieEquiv (θ₁) x)).val = complexificationLieEquiv P.theta (e x).val) ∧
      (∀ x, (e (complexificationConjugation (l₀) x)).val = complexificationConjugation (g₀) (e x).val) ∧
      ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val := by
  let O := signatureKernelCut P hθ D Q C hD hz
  have hT (X : U) : complexificationLieEquiv (signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
      X.val ∈ U := by
    rw [← hθ]
    exact O.cartan_block _ X.property
  rw [hθ]
  exact signature_kernel_embedding (X₀)
    (tailAxes_inj (ε := ε) (δ := δ) hr ht) (tailAxes_opposite hr ht)
    (tailAxes_color hr ht) (tailAxes_length hr ht) (d₀) (signature_paired_grading P hθ D Q C hD)
    (fun i ↦ (hz _).mpr ⟨i,rfl⟩) hT (fun X ↦ O.real_block _ X.property)

end ClassicalFPP.SectionSix
