import AlgebraicFPP.OrdinaryStabilizerFamily
import ClassicalFPP.SectionEightSplitSpectrum
import ClassicalFPP.SectionEightPlaneStabilizer

/-! The minimal compact stabilizer lies in the stabilizer of each wall. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)

variable (hd : n = 2*r+δ)
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory OrdinaryGrading
open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups CompactHecke
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {R : P.pairCoordinates.Presentation}

local notation "S" => C.splitElement hd
local notation "M" => stabilizerGroup P S R

include hA hK in
theorem stabilizer_planes (k : R.K) (hk : k ∈ M) (i : Fin r) :
    R.pair.adjoint k (C.splitPositive hd i) = C.splitPositive hd i ∧
    R.pair.adjoint k (C.splitNegative hd i) = C.splitNegative hd i := by
  have he : atPoint (R.point k) P.adjoint = R.pair.adjoint k := R.adjoint _
  rw [← he]
  exact C.point_fixes_planes hd hA hK _ (by rw [he]; exact hk) i

include hA hK in
theorem stabilizer_axis (k : R.K) (hk : k ∈ M) (i : Fin r) :
    R.pair.adjoint k (C.splitAxis hd i) = C.splitAxis hd i := by
  obtain ⟨he,hf⟩ := C.stabilizer_planes hd hA hK k hk i
  rw [splitAxis,map_add,he,hf]

include hA hK in
theorem stabilizer_block (d : Fin r → ℝ) :
    M ≤ stabilizerGroup P (C.blockElement hd d) R := by
  intro k hk
  change R.pair.adjoint k (C.blockElement hd d) = C.blockElement hd d
  simp only [blockElement,map_sum,map_smul,C.stabilizer_axis hd hA hK k hk]

include hA hK in
theorem stabilizer_lift (d : Fin r → ℝ) (k : R.K) (hk : k ∈ M) :
    ∃ p : WithConv (rationalStabilizerCoordinate P.adjoint (C.blockElement hd d) →ₐ[ℂ] ℂ),
      stabilizerImage P (C.blockElement hd d) R p.ofConv = k :=
  (stabilizer_membership P _ R k).mpr (C.stabilizer_block hd hA hK d hk)

variable (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)

include hr in
theorem real_block (d : Fin r → ℝ) :
    complexificationConjugation g (C.blockElement hd d) = C.blockElement hd d := by
  simp only [blockElement,map_sum,complexificationConjugation_smul,Complex.conj_ofReal,hr]

include hr in
theorem real_splitElement : complexificationConjugation g S = S := by
  rw [C.splitElement_eq_block,C.real_block hd hr]

end ClassicalFPP.SectionEight.StarCoordinates
