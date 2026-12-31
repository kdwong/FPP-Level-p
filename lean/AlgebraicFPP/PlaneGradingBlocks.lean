import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCommonLevi
import ClassicalFPP.MatrixResolutionSpectrum
import ClassicalFPP.SignedMatrixGrading
import AlgebraicFPP.PlaneCentralizer

/-! Compact centralizers and ordinary projections in a common weight decomposition. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven.SignedOrder OrdinaryInduction
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
    {R : MatrixResolution ι J} {d c : ι → ℝ} {X Y : Matrix J J ℂ}

namespace MatrixResolution.Grading
theorem commutes (hX : R.Grading X d) (hY : R.Grading Y c)
    (he : ∀ i j, d i = d j → c i = c j) (T : Matrix J J ℂ) (hT : ⁅X,T⁆ = 0) :
    ⁅Y,T⁆ = 0 := by
  apply R.ext_block
  intro i j
  rw [hY.bracket,map_zero]
  by_cases h : d i = d j
  · rw [he i j h, sub_self,Complex.ofReal_zero,zero_smul]
  rw [hX.eigen_block (c := 0) (by rw [hT,Complex.ofReal_zero,zero_smul])
    i j (sub_ne_zero.mpr h),smul_zero]

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {H Z : g}

theorem centralizer_le (hX : R.Grading (L H) d) (hY : R.Grading (L Z) c)
    (hl : Function.Injective L) (he : ∀ i j, d i = d j → c i = c j) :
    SRV.elementCentralizer H ≤ SRV.elementCentralizer Z := by
  intro T ht
  change ⁅H,T⁆ = 0 at ht
  change ⁅Z,T⁆ = 0
  apply hl
  rw [LieHom.map_lie,map_zero]
  exact hX.commutes hY he _ (by rw [← LieHom.map_lie, ht,map_zero])

theorem flags_le (hX : R.Grading (L H) d) (hY : R.Grading (L Z) c)
    (hl : Function.Injective L) (he : ∀ i j, c i < c j → d i < d j) :
    nonnegativeAdjointSubalgebra H ≤ nonnegativeAdjointSubalgebra Z :=
  fun T ht ↦ (hY.mem_iff hl T).mpr fun i j hij ↦ hX.upper ht i j (he i j hij)

theorem positive_entry (hX : R.Grading (L H) d) {T : g}
    (hT : T ∈ positiveAdjointSpace H) {i j} (hij : d i ≤ d j) :
    R.block i j (L T) = 0 := by
  change T ∈ ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (ad ℂ g H).eigenspace z at hT
  induction hT using Submodule.iSup_induction' with
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | mem z x hx =>
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero,map_zero]
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | mem hz x hx =>
      have eq : ⁅H,x⁆ = z • x := Module.End.mem_eigenspace_iff.mp hx
      have e := hX.bracket i j (L x)
      rw [← L.map_lie,eq,map_smul,map_smul] at e
      apply (smul_eq_zero.mp (show (z - ((d i-d j : ℝ):ℂ)) • R.block i j (L x) = 0 by
        rw [sub_smul,e,sub_self])).resolve_left
      apply sub_ne_zero.mpr
      intro h
      rw [h, Complex.ofReal_re] at hz
      exact (not_lt_of_ge hij) (sub_pos.mp hz)

#print axioms positive_entry
end MatrixResolution.Grading

namespace SectionSeven.SignedOrder
variable {r : ℕ}

theorem grade_injective (a : Grade r) : Function.Injective (eigenvalue a.val) := by
  have hn (p : Fin r ⊕ Fin r) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a.val p ≠ 0 := by
    rcases p with i|i
    · intro e
      rw [weight_pos] at e
      exact Sum.inl_ne_inr (a.property (show
        splitDiagonalWeights (R := ℝ) a.val (.inl i) =
        splitDiagonalWeights (R := ℝ) a.val (.inr i) by rw [weight_pos,weight_neg,e,neg_zero]))
    intro e
    rw [weight_neg,neg_eq_zero] at e
    exact Sum.inl_ne_inr (a.property (show
      splitDiagonalWeights (R := ℝ) a.val (.inl i) =
      splitDiagonalWeights (R := ℝ) a.val (.inr i) by rw [weight_neg,weight_pos,e,neg_zero]))
  rintro (_|p) (_|q) he
  · rfl
  · exact (hn q he.symm).elim
  · exact (hn p he).elim
  · exact congrArg some (a.property he)

#print axioms grade_injective
end SectionSeven.SignedOrder
end ClassicalFPP
