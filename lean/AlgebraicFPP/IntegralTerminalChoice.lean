import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalPlanes

/-! Choice of one compact element for all the deformations in Proposition 6.4. -/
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

/-- The correction acts trivially on the small row and preserves every
plane matrix, the original flag and all the moving directions. -/
def HasCorrection : Prop :=
  ∃ (k : Pts) (v : Grade R.blockNumber), pointRepresentation d.small k = 1 ∧
    (∀ X, agreesOnPlanes f X (correction (P := P) k X)) ∧
    (correction (P := P) k ((F).H u.val) = (F).H v.val) ∧
    nonnegativeAdjointSubalgebra ((F).H v.val) =
      nonnegativeAdjointSubalgebra ((F).H u.val) ∧
    ∀ I, R.Admissible I → ∀ i, R.exponents i ≠ 0 ∨ i ∈ R.movingBlocks I →
      correction (P := P) k ((F).axis i) = (F).axis i

include hp hc in
theorem correction_on_paired_axes (k : Pts)
    (s : Fin (R.c+R.d) → ℂ) (hs : ∀ i, s i * s i = 1)
    (hx : ∀ i, atPoint k.ofConv d.large (R.extendedBasis i) = (-s i) • R.extendedBasis i)
    (hy : pointRepresentation d.small k = 1)
    (h : ∀ i, s ((u₀) i) = 1) :
    M.HasCorrection hf d u := by
  have he := d.correction_entries hθ hp hc k s hx hy
  have ht := M.fixes_blocks hf _ s hs he h
  refine ⟨k,u,hy,fun X ↦ fixes_planes _ s he (fun _ ↦ ⟨h _,h _⟩) X,
    (F).fixes_parameter _ _ (fun i _ ↦ ht i),rfl,fun _ _ i _ ↦ ht i⟩

include hp hc K hr in
theorem correction_with_remainder (h : (R.c+R.d) % 2 = 0 ∨ 0 < R.d) :
    M.HasCorrection hf d u := by
  by_cases h₀ : (R.c+R.d) % 2 = 0
  · obtain ⟨k,hk,hk'⟩ := d.reverse_all hθ K hr h₀
    exact M.correction_on_paired_axes hf d hp hc u k (fun _ ↦ 1) (fun _ ↦ one_mul _)
      (fun i ↦ by simpa using hk' i) hk (fun _ ↦ rfl)
  let j : Fin (R.c+R.d) := ⟨R.c,by omega⟩
  obtain ⟨k,hk,hk'⟩ := d.reverse_except hθ K hr (by omega) j
  refine M.correction_on_paired_axes hf d hp hc u k (fun i ↦ if i = j then -1 else 1)
    (fun i ↦ by split <;> simp) hk' hk (fun i ↦ if_neg ?_)
  intro e
  exact i.isLt.ne (congrArg Fin.val e)

#print axioms correction_with_remainder
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
