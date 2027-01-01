import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalChoice

/-! The correction for split odd rows in Proposition 6.4. -/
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

open IntegralDatum RowRotation BlockAxes WithConv
local notation "E" => Fin (R.c+R.d) ⊕ Fin R.c
local notation "Pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
variable {P hθ f}
namespace LineAxes

variable (d : Actions P f)
    (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)
    (u : Grade R.blockNumber)
local notation "F" => (M.blocks hf).F

include hp hc K hr in
theorem exists_correction
    (hy : ∀ i, 0 < u.val i)
    (ho : ∀ i j, R.exponents i < R.exponents j → u.val i < u.val j)
    (ha : ∃ I, R.Admissible I) :
    M.HasCorrection hf d u := by
  by_cases h : (R.c + R.d) % 2 = 0 ∨ 0 < R.d
  · exact M.correction_with_remainder hf d hp hc K hr u h
  have hd : R.d = 0 := by omega
  have hn := R.no_planes_of_split hd
  obtain ⟨i,hm,h₀,hi⟩ := terminal_zero u ho hd (by omega) ha
  obtain ⟨t|t,rfl⟩ := R.slot.surjective i
  case inr => exact (Nat.not_lt_zero t.val (hn ▸ t.isLt)).elim
  let l := R.slot (.inl t)
  let w := (u₀) (R.realNumbering (R.realAxis t))
  let s : Fin (R.c+R.d) → ℂ := fun i ↦ if i = w then -1 else 1
  obtain ⟨k,hk,hk'⟩ := d.reverse_except hθ K hr (by omega) w
  let e := correction (P := P) k
  have hs (i) : s i * s i = 1 := by unfold s; split <;> simp
  have he := d.correction_entries hθ hp hc k s hk' hk
  have ht (i : Fin R.blockNumber) :
      e ((F).axis i) = if i = l then - (F).axis i else (F).axis i := by
    obtain ⟨j|j,rfl⟩ := R.slot.surjective i
    case inr => exact (Nat.not_lt_zero j.val (hn ▸ j.isLt)).elim
    rw [blocks_line,M.correct_entry e s hs he]
    by_cases hj : j = t
    · subst j
      simp [s,w,l]
    simp [s,w,l,(u₀).injective.eq_iff,R.realNumbering.injective.eq_iff,
      R.slot.injective.eq_iff,R.realAxis.injective.eq_iff,hj]
  refine ⟨k,turnLast u l,hk,fun X ↦ fixes_planes e s he (fun j ↦
    (Nat.not_lt_zero j.val (hn ▸ j.isLt)).elim) X,(F).turn_grading e u l ht,
    (F).turnLast_flag (fun _ _ h₁ _ _ h₂ h₃ η ↦ M.blocks_missing_short hf hd h₁ h₂ h₃ η)
      u l hy hm,?_⟩
  intro I hI j hj
  rw [ht,if_neg]
  rintro rfl
  exact hj.elim (fun hne ↦ hne h₀) (hi I hI)

#print axioms exists_correction
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
