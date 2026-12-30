import ClassicalFPP.SectionEightChainTransfer

/-! Unfolding the weights of a positive unitary factor. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.PositiveChain
open StarCoordinates SectionSeven

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n d : ℕ}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {v : Fin n → ℝ} (T : PositiveChain (Sites.ofWeight m hm hp) d v)
  (C : StarCoordinates D n)

/-- The second unitary row enters with the opposite sign because its
compact coordinates were folded. -/
def factorWeight (w : UnitaryWeight T.p T.q) : Dual ℂ D.h :=
  (∑ i, (w.top i : ℂ) • C.basis (T.rows.top i)) -
  ∑ j, (w.bottom j : ℂ) • C.basis (T.rows.bottom j)

/-- The two unitary changes unfold to the two exterior-square changes,
independently of a common determinant twist. -/
theorem factorWeight_shift (w : UnitaryWeight T.p T.q)
    (u : UnitaryDirection) (i : Fin T.p) (j : Fin T.q) :
    T.factorWeight C (w.shift u i j) - T.factorWeight C w =
      C.weight (T.changed u i j) - C.weight m := by
  rw [changed,C.weight_change m (T.rows.distinct i j)]
  cases u <;> simp [factorWeight,UnitaryWeight.shift,Rows.sign,add_smul,sub_smul,
    ite_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib] <;> abel

end ClassicalFPP.SectionEight.PositiveChain
