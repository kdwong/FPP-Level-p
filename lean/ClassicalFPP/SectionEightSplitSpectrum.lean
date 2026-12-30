import ClassicalFPP.MatrixParabolic
import ClassicalFPP.SignedMatrixGrading
import ClassicalFPP.SectionEightBlockStabilizer
import ClassicalFPP.SectionEightSplitCentralizer
import ClassicalFPP.SectionEightSplitParabolic
import ClassicalFPP.SectionEightExchangeWeights

/-! The simultaneous eigenspaces of the split axes and the two ordinary
parabolic subalgebras at an exchange wall. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open SignedSpectrum
local notation "L" => C.defining
local notation "J₀" => SignedSpectrum.Index (Fin r)

/-- The projections onto the two nonzero eigenspaces of each split axis
and onto their common kernel. -/
def axisResolution : MatrixResolution J₀ J :=
  SignedSpectrum.resolution (fun j ↦ L (C.splitAxis hd j))

local notation "R" => C.axisResolution hd

theorem block_grading (d : Fin r → ℝ) :
    (R).Grading (L (C.blockElement hd d)) (value d) := by
  simp only [blockElement,map_sum,map_smul]
  exact SignedSpectrum.grading (fun i ↦ L (C.splitAxis hd i)) (C.splitAxis_cube hd)
    (C.splitAxis_disjoint hd) d

theorem splitElement_eq_block : C.splitElement hd = C.blockElement hd regularHeight := by
  simp only [blockElement,regularHeight_eq,Complex.ofReal_sub,Complex.ofReal_natCast,splitElement]

theorem split_grading : (R).Grading (L (C.splitElement hd)) (value regularHeight) := by
  rw [C.splitElement_eq_block]
  exact C.block_grading hd regularHeight

theorem split_mem_iff (Y : 𝔤) :
    Y ∈ C.splitParabolic hd ↔ (R).Upper (value regularHeight) (L Y) :=
  (C.split_grading hd).mem_iff C.defining_injective Y

theorem blockElement_single (a : Fin r) :
    C.blockElement hd (Pi.single a 1) = C.splitAxis hd a := by
  rw [blockElement,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp
  intro j _ hj
  simp [Pi.single_apply,hj]

theorem blockElement_pair (a b : Fin r) :
    C.blockElement hd (pairHeight a b) = C.splitAxis hd a + C.splitAxis hd b := by
  rw [← C.blockElement_single hd a,← C.blockElement_single hd b]
  simp only [blockElement,pairHeight,Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem blockElement_difference (a b : Fin r) :
    C.blockElement hd (differenceHeight a b) = C.splitAxis hd a - C.splitAxis hd b := by
  rw [← C.blockElement_single hd a,← C.blockElement_single hd b]
  simp only [blockElement,differenceHeight,Pi.sub_apply,Complex.ofReal_sub,sub_smul,
    Finset.sum_sub_distrib]

theorem pair_grading (a b : Fin r) :
    (R).Grading (L (C.splitAxis hd a + C.splitAxis hd b)) (value (pairHeight a b)) := by
  rw [← C.blockElement_pair]
  exact C.block_grading hd _

theorem difference_grading (a b : Fin r) :
    (R).Grading (L (C.splitAxis hd a - C.splitAxis hd b)) (value (differenceHeight a b)) := by
  rw [← C.blockElement_difference]
  exact C.block_grading hd _

section Exchange
variable {m : ℕ} (he : n = 2*(m+1)+δ) (i : Fin m)

/-- The parabolic obtained by merging two adjacent split heights. -/
def exchangeParabolic : LieSubalgebra ℂ (𝔤) :=
  nonnegativeAdjointSubalgebra (C.blockElement he (exchangeHeight i))

theorem exchange_mem_iff (Y : 𝔤) :
    Y ∈ C.exchangeParabolic he i ↔
      (C.axisResolution he).Upper (value (exchangeHeight i)) (L Y) :=
  (C.block_grading he (exchangeHeight i)).mem_iff C.defining_injective Y

theorem split_le_exchange : C.splitParabolic he ≤ C.exchangeParabolic he i := by
  intro Y hy
  rw [C.exchange_mem_iff]
  exact fun a b h ↦ (C.split_mem_iff he Y).mp hy a b (exchange_lt_regular i a b h)

theorem split_of_exchange {Y : 𝔤} (hy : Y ∈ C.exchangeParabolic he i)
    (hp : (C.axisResolution he).block (pos i.succ) (pos i.castSucc) (L Y) = 0)
    (hn : (C.axisResolution he).block (neg i.castSucc) (neg i.succ) (L Y) = 0) :
    Y ∈ C.splitParabolic he := by
  rw [C.split_mem_iff]
  intro a b h
  rcases regular_lt_exchange i a b h with ht|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (C.exchange_mem_iff he i Y).mp hy a b ht
  · exact hp
  exact hn

end Exchange
end ClassicalFPP.SectionEight.StarCoordinates
