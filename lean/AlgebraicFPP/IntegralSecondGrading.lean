import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralRotationEntries
import AlgebraicFPP.IntegralDiscreteCoefficient
import AlgebraicFPP.IntegralExtremalEvaluation
import ClassicalFPP.ComplexifiedFixedAlgebra

/-! A second grading in the ordinary Levi of the orthogonal group. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 270000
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

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes R.c R.d

variable (M : LineAxes P hθ f) (hf : 0 < R.f)

open IntegralDatum RowRotation BlockAxes WithConv
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "E" => Fin (R.c+R.d) ⊕ Fin R.c
local notation "Pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
variable {P hθ f}
namespace LineAxes


open RealFrame PairedAxes
variable (f)
def plusEntry : Fin R.c ↪ (Idx) :=
  ⟨fun j ↦ f.axis (.inl ((u₀) j)),fun _ _ he ↦ (u₀).injective (Sum.inl.inj (f.axis.injective he))⟩

def minusEntry : Fin R.c ↪ (Idx) :=
  ⟨fun j ↦ f.axis (.inr j), fun _ _ he ↦ Sum.inr.inj (f.axis.injective he)⟩

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (G)] in
theorem separate (i j : Fin R.c) : plusEntry f i ≠ minusEntry f j :=
  fun h ↦ nomatch f.axis.injective h

local notation "l" => plusEntry f
local notation "r" => minusEntry f

variable (P hθ)

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem grading_matrix (z : Fin R.blockNumber → ℝ) :
    (L) ((M.blocks hf).F.H z) = PairedAxes.split (l) (r) ((fun i ↦ (z i:ℂ)) ∘ R.blockAt) := by
  change L (M.F.H (z ∘ R.blockAt)) = _
  rw [M.F.expand,map_sum,PairedAxes.split]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,M.axes]
  have hh : L (((J₀) (pairedBasis (R.c+R.d) R.c ((u₀) i,i))).val) =
      symmetricUnit ((l) i) ((r) i) := signatureFrame_entry P hθ f _ _
  rw [hh]
  rfl

include hθ in
theorem paired_generator (hr : P.AdjointDefinedOverReal)
    (i j : Fin R.c) (hne : j ≠ i) :
    ∃ K : G, P.compactAdjoint K = K ∧ L K = Complex.I • rotation (l) (r) i j := by
  let v : SpinPlanes (R.c+R.d) R.c := .inl ⟨((u₀) j,(u₀) i),(u₀).injective.ne hne⟩
  let w : SpinPlanes (R.c+R.d) R.c := .inr ⟨(j,i),hne⟩
  let k := signaturePlane P hθ f v + signaturePlane P hθ f w
  refine ⟨Complex.I • P.inclusion k,?_,?_⟩
  · have hm : P.inclusion k ∈ complexifiedLieSubalgebra (fixedLieSubalgebra P.theta) := by
      rw [← P.range_eq_fixed]
      exact ⟨k,rfl⟩
    have ht := (SectionFour.complexified_fixed_iff P.theta P.isCartan.1 _).mp hm
    have hσ : complexificationConjugation _ (P.inclusion k) = P.inclusion k := by
      have ht' (p : SpinPlanes (R.c+R.d) R.c) :
          complexificationConjugation _ (P.inclusion (signaturePlane P hθ f p)) =
            P.inclusion (signaturePlane P hθ f p) :=
        (ABPTV.InvariantDifferentials.inclusion_real P hr _).trans
          (congrArg P.inclusion (signaturePlane_real P hθ f hr p))
      rw [show k = signaturePlane P hθ f v + signaturePlane P hθ f w from rfl,
        map_add,map_add,ht',ht']
    rw [CartanPair.compactAdjoint_smul,CartanPair.compactAdjoint,hσ,ht,Complex.conj_I,
      neg_smul,smul_neg,neg_neg]
  rw [map_smul]
  refine congrArg (fun a ↦ Complex.I • a) ?_
  change signatureRealCompactMatrix P k = _
  rw [show k = _ + _ from rfl,map_add,signaturePlane_matrix,signaturePlane_matrix]
  rfl

include hθ in
theorem paired_grading (hr : P.AdjointDefinedOverReal) :
    ∃ K : G, P.compactAdjoint K = K ∧ L K = fullRotation R (l) (r) := by
  have hx (i : Fin R.r) : R.realNumbering (R.minusAxis i) ≠ R.realNumbering (R.plusAxis i) :=
    R.realNumbering.injective.ne (fun h ↦ nomatch h)
  choose k hk hm using fun i ↦ paired_generator P hθ f hr _ _ (hx i)
  refine ⟨∑ i, k i,?_,by simp only [map_sum,hm,fullRotation]⟩
  simp only [CartanPair.compactAdjoint,map_sum,←Finset.sum_neg_distrib] at hk ⊢
  exact Finset.sum_congr rfl fun i _ ↦ hk i

#print axioms paired_grading
#print axioms grading_matrix
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
