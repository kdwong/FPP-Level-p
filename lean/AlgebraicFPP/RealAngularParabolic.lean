import AlgebraicFPP.RealAngularOrder
import AlgebraicFPP.TypeACoroot
import AlgebraicFPP.CompatibleCartan

/-! The actual real parabolic and compatible chamber for the angular grading. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

def grading (v : Fin n → ℝ) : C.fullCartan.h :=
  C.embed (TypeC.diag C.q (angularRow v))

theorem grading_entry (v : Fin n → ℝ) (i : J) :
    C.fullCoordinates.e i (C.grading v) = (planeEntries (angularRow v) i : ℂ) := by
  change (C.matrixRealization.coordinates 0).e i (C.embed (TypeC.diag C.q (angularRow v))) = _
  rw [C.entry_embed]
  rcases i with i|i|i <;> simp [entries,TypeC.diag,planeEntries]

theorem grading_real (v : Fin n → ℝ) (a : C.fullCartan.h.root) :
    (a.val (C.grading v)).im = 0 := by
  obtain ⟨i,j,_,he⟩ := C.fullCoordinates.roots a
  change (C.fullCartan.rootSystem.root a (C.grading v)).im = 0
  rw [he,LinearMap.sub_apply,C.grading_entry,C.grading_entry,Complex.sub_im,
    Complex.ofReal_im,Complex.ofReal_im,sub_zero]

theorem grading_adapted (hv : Antitone v) (a : C.fullCartan.h.root)
    (ha : C.fullCartan.rootBase.IsPos a) : 0 ≤ (a.val (C.grading v)).re := by
  obtain ⟨i,j,_,he⟩ := C.fullCoordinates.roots a
  have hp := (C.fullCartan.rootBase_isPos_iff a).mp ha
  change 0 < (C.fullCartan.rootSystem.root a C.fullCartan.positiveElement).re at hp
  rw [he,LinearMap.sub_apply,Complex.sub_re,sub_pos] at hp
  change ((C.matrixRealization.coordinates 0).e j (C.embed C.regularElement)).re <
    ((C.matrixRealization.coordinates 0).e i (C.embed C.regularElement)).re at hp
  rw [C.regular_entry,C.regular_entry] at hp
  change 0 ≤ (C.fullCartan.rootSystem.root a (C.grading v)).re
  rw [he,LinearMap.sub_apply,Complex.sub_re,C.grading_entry,C.grading_entry,
    Complex.ofReal_re,Complex.ofReal_re,sub_nonneg]
  exact plane_order (angular_antitone hv) (angular_nonneg v) hp

theorem grading_negative (hp : ∃ i, 1 < v i) :
    ∃ a : C.fullCartan.h.root, (a.val (C.grading v)).re < 0 := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨a,he⟩ := C.fullCoordinates.differences (.inr (.inr i)) (.inr (.inl i)) (by simp)
  refine ⟨a,?_⟩
  change (C.fullCartan.rootSystem.root a (C.grading v)).re < 0
  rw [he,LinearMap.sub_apply,C.grading_entry,C.grading_entry,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_re]
  simp only [planeEntries, Sum.elim_inr, Sum.elim_inl, Pi.neg_apply, angularRow]
  linarith [show v i - 1 ≤ shiftedRow v i from le_max_left _ _]

def parabolic (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (hv : Antitone v) (hp : ∃ i, 1 < v i) : ProperThetaStableParabolic P
      (compactGradingStabilizer P (C.grading v).val) :=
  properThetaStableParabolicOfGrading P C.fullCartan (C.grading v)
    (C.imaginary_diagonal hD hn (angularRow v)) (TypeC.diag C.q (angularRow v)).val.property
    (C.grading_real v) (C.grading_adapted hv) (C.grading_negative hp) C.stable_cartan

def chambers (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (hv : Antitone v) (hp : ∃ i, 1 < v i) :
    D.CompatibleChambers (B := compactGradingStabilizer P (C.grading v).val)
      (C.parabolic hD hn hv hp) where
  contains T := (C.embed T).property
  positive := C.regularElement
  compact := C.compact_chamber
  regular a _ := C.fullCartan.regular a
  full a _ := C.fullCartan.rootBase_isPos_iff a


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
