import AlgebraicFPP.Symplectic.PolarDensity
import AlgebraicFPP.Symplectic.RealQuotientPoint
import AlgebraicFPP.ReductiveLevis

/-! Real points of a real algebraic subgroup of a compact group. -/

noncomputable section
open Langlands.RealCoveringGroups WithConv MeasureTheory TopologicalSpace
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule CompactHecke SectionTen CompactMultiplicity

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℝ B] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (K : CompactRealization A) (p : A →ₐc[ℝ] B)

local notation "C" => ℂ ⊗[ℝ] A
local notation "γ" => CoordinateConjugation.complexification A
local notation "r" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) p
local notation "ε" => K.complexPoints

include K in
/-- Every real closed algebraic subgroup of a real compact group
has Zariski dense real points, including when the subgroup is disconnected. -/
theorem real_quotient_separating (hs : Function.Surjective (r)) :
    SeparatingPointFamily (fun k : B →ₐ[ℝ] ℝ ↦ complexPoint B k) := by
  letI : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B) := Algebra.FiniteType.of_surjective (r).toAlgHom hs
  have hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B) :=
    fun _ _ he ↦ (affine (ℂ ⊗[ℝ] B)).separates fun q ↦ he q.ofConv
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let y := (compactIntegral (ε) K.regular).ofConv
  have hy := (integral_iff K.algebraicPoints y).mp
    (compactIntegral_isLeftIntegral (ε) K.regular K.separating)
  have hp := haar_positive (γ) (ε) K.regular K.separating K.evaluation_conjugate
  have hreal (a : C) : y ((γ).equiv a) = conj (y a) := by
    let μ : Measure K.K :=
      Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts K.K)
    change (∫ t, ((ε) t).ofConv ((γ).equiv a) ∂μ) = conj (∫ t, ((ε) t).ofConv a ∂μ)
    simp_rw [K.evaluation_conjugate]
    exact integral_conj
  have hsym : (regularForm (γ) y).IsSymm := by
    constructor
    intro a b
    change conj (y ((γ).equiv a * b)) = y ((γ).equiv b * a)
    rw [← hreal, (γ).map_mul, (γ).involutive, mul_comm]
  intro a b h
  refine quotient_fixed_points_separate K.algebraicPoints hB (γ)
    (CoordinateConjugation.complexification B) (r) (conjugate_quotient p)
    y hy hsym hp hs a b ?_
  intro q hq
  obtain ⟨k, hk⟩ := realPoint_of_fixed q hq
  rw [hk]
  exact h k

end ClassicalFPP.ABPTV.CompactRealization
