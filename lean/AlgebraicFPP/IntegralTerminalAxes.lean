import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalEntries
import AlgebraicFPP.IntegralFlagFrame

/-! Restriction of a row reflection to the scalar axes of the line and plane blocks. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes R.c R.d

variable (M : LineAxes P hθ f) (hf : 0 < R.f)


namespace LineAxes

local notation "E" => Fin (R.c+R.d) ⊕ Fin R.c
local notation "F" => (M.blocks hf).F
variable {P hθ f}

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] ρ in
include M in
theorem correct_entry
    (e : (G) ≃ₗ⁅ℂ⁆ (G)) (s : Fin (R.c+R.d) → ℂ)
    (hs : ∀ i, s i * s i = 1)
    (he : ∀ X i j, L (e X) (f.axis i) (f.axis j) * Sum.elim s (fun _ ↦ (1:ℂ)) j =
      Sum.elim s (fun _ ↦ (1:ℂ)) i * L X (f.axis i) (f.axis j))
    (t : R.Axis) :
    e (realEntry P hθ f t) = s ((u₀) (R.realNumbering t)) • realEntry P hθ f t := by
  let m := R.realNumbering t
  let i : E := .inl ((u₀) m)
  let j : E := .inr m
  let r : E → ℂ := Sum.elim s (fun _ ↦ 1)
  have hsq (l) : r l * r l = 1 := by cases l with
    | inl l => exact hs l
    | inr l => exact one_mul _
  have hmat : L (realEntry P hθ f t) = symmetricUnit (f.axis i) (f.axis j) :=
    signatureFrame_entry P hθ f ((u₀) m) m
  apply M.F.faithful
  rw [M.matrix,map_smul,hmat]
  ext v w
  obtain ⟨x,rfl⟩ := f.axis.surjective v
  obtain ⟨y,rfl⟩ := f.axis.surjective w
  have hne : r y ≠ 0 := left_ne_zero_of_mul_eq_one (hsq _)
  apply mul_right_cancel₀ hne
  rw [he,hmat,Matrix.smul_apply,smul_eq_mul]
  change r x * symmetricUnit _ _ _ _ = r i * symmetricUnit _ _ _ _ * r y
  have hj : r j = 1 := rfl
  have hij : i ≠ j := Sum.inl_ne_inr
  by_cases hx : x = i
  · subst x
    by_cases hy : y = j
    · rw [hy,hj,mul_one]
    simp [symmetricUnit,single_apply,f.axis.injective.eq_iff,Ne.symm hy,hij.symm]
  by_cases hx' : x = j
  · subst x
    by_cases hy : y = i
    · subst y
      rw [hj,one_mul,mul_comm (r i),mul_assoc,hsq,mul_one]
    simp [symmetricUnit,single_apply,f.axis.injective.eq_iff,Ne.symm hy,Ne.symm hx]
  simp [symmetricUnit,single_apply,f.axis.injective.eq_iff,Ne.symm hx,Ne.symm hx']

#print axioms correct_entry
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
