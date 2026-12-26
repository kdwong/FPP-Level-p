import ClassicalFPP.SectionSixSignedCoordinateProjection
import Mathlib.Logic.Equiv.Fin.Basic

/-! Restriction of the full half-sum in a prescribed compact coordinate order. -/

noncomputable section
open Module LieAlgebra LieModule
open scoped Classical BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem nonnegativeHeightBasis_map_plane {I J V W : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ef : Basis (I ⊕ J) ℂ V) (ec : Basis I ℂ W) (A : V →ₗ[ℂ] W)
    (ηf : V →+ ℝ) (ηc : W →+ ℝ)
    (hp : ∀ i, A (ef (.inl i)) = ec i)
    (hh : ∀ i, ηf (ef (.inl i)) = ηc (ec i)) (i : I) :
    A (nonnegativeHeightBasis ef ηf (.inl i)) = nonnegativeHeightBasis ec ηc i := by
  by_cases hi : ηc (ec i) < 0 <;>
    simp [nonnegativeHeightBasis_apply, hh, hi, hp]

theorem nonnegativeHeightBasis_map_zero {I J V W : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ef : Basis (I ⊕ J) ℂ V) (A : V →ₗ[ℂ] W) (ηf : V →+ ℝ)
    (hz : ∀ j, A (ef (.inr j)) = 0) (j : J) :
    A (nonnegativeHeightBasis ef ηf (.inr j)) = 0 := by
  rw [nonnegativeHeightBasis_apply]
  split_ifs <;> simp only [map_neg, hz, neg_zero]

section Cartan
variable {M I J W : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Subsingleton J]
  [AddCommGroup W] [Module ℂ W]
  (E : Type*) (ef : Basis (I ⊕ J) ℂ (Module.Dual ℂ h)) (ec : Basis I ℂ W)
  (A : Module.Dual ℂ h →ₗ[ℂ] W) (T : h) (η : W →+ ℝ)

theorem full_halfSum_restrict_compact_order
    (positive : h.root → Prop)
    (hp : ∀ i, A (ef (.inl i)) = ec i) (hz : ∀ j, A (ef (.inr j)) = 0)
    (heval : ∀ ν, η (A ν) = (ν T).re)
    (hroots : Set.range (fun α : h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E ef)
    (hpositive : ∀ α, positive α ↔ 0 < (α.val T).re)
    (hdisjoint : Nonempty E → ¬ Nonempty J)
    {n : ℕ} (f : Fin n ≃ I)
    (hn : ∀ i, 0 ≤ η (nonnegativeHeightBasis ec η (f i)))
    (hs : Nonempty E → ∀ i, 0 < η (nonnegativeHeightBasis ec η (f i)))
    (hj : Nonempty J → ∀ i, 0 < η (nonnegativeHeightBasis ec η (f i)))
    (ha : StrictAnti (fun i ↦ η (nonnegativeHeightBasis ec η (f i)))) :
    A (cartanRootHalfSum h positive) =
      ∑ i : Fin n,
        ((((n - (i.val + 1) : ℕ) : ℂ) + (Fintype.card J : ℂ) +
          if Nonempty E then 1 / 2 else 0)) • nonnegativeHeightBasis ec η (f i) := by
  let ηf := cartanWeightRealEvaluation h T
  let bf := nonnegativeHeightBasis ef ηf
  let bc := nonnegativeHeightBasis ec η
  let m := Fintype.card J
  let g : Fin m ≃ J := (Fintype.equivFin J).symm
  let ff : Fin (n + m) ≃ I ⊕ J := finSumFinEquiv.symm.trans (Equiv.sumCongr f g)
  have hleft (i : Fin n) : ff (Fin.castAdd m i) = .inl (f i) := by simp [ff]
  have hright (j : Fin m) : ff (Fin.natAdd n j) = .inr (g j) := by simp [ff]
  have hep (i : I) : ηf (ef (.inl i)) = η (ec i) :=
    (heval (ef (.inl i))).symm.trans (congrArg η (hp i))
  have hez (j : J) : ηf (ef (.inr j)) = 0 := by
    change (ef (.inr j) T).re = 0
    rw [← heval, hz, map_zero]
  have hpl (i : I) : ηf (bf (.inl i)) = η (bc i) := by
    rw [nonnegativeHeightBasis_height, nonnegativeHeightBasis_height, hep]
  have hzr (j : J) : ηf (bf (.inr j)) = 0 := by
    rw [nonnegativeHeightBasis_height, hez, abs_zero]
  have hL (i : Fin n) : ηf (bf (ff (Fin.castAdd m i))) = η (bc (f i)) := by rw [hleft, hpl]
  have hR (j : Fin m) : ηf (bf (ff (Fin.natAdd n j))) = 0 := by rw [hright, hzr]
  have hnonneg : ∀ k, 0 ≤ ηf (bf (ff k)) := by
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [hL]
      exact hn i
    · rw [hR]
  have hshort : Nonempty E → ∀ k, 0 < ηf (bf (ff k)) := by
    intro hE k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [hL]
      exact hs hE i
    · exact (hdisjoint hE ⟨g j⟩).elim
  have hanti : StrictAnti (fun k ↦ ηf (bf (ff k))) := by
    intro k
    refine Fin.addCases ?_ ?_ k
    · intro i l
      refine Fin.addCases ?_ ?_ l
      · intro j hij
        change ηf (bf (ff (Fin.castAdd m j))) < ηf (bf (ff (Fin.castAdd m i)))
        rw [hL, hL]
        exact ha (show i < j from hij)
      · intro j _
        change ηf (bf (ff (Fin.natAdd n j))) < ηf (bf (ff (Fin.castAdd m i)))
        rw [hR, hL]
        exact hj ⟨g j⟩ i
    · intro i l
      refine Fin.addCases ?_ ?_ l
      · intro j hij
        have hi := i.isLt
        have hj := j.isLt
        change n + i.val < j.val at hij
        omega
      · intro j hij
        have he : i = j := g.injective (Subsingleton.elim (g i) (g j))
        subst j
        exact (lt_irrefl _ hij).elim
  have hr : Set.range (fun α : h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E (bf ∘ ff) := by
    rw [compactRowCoordinateRoots_reindex ff bf, nonnegativeHeightBasis_roots]
    exact hroots
  have hpos : positive = fun α ↦ 0 < (α.val T).re := funext (fun α ↦ propext (hpositive α))
  have hsum : cartanRootHalfSum h positive =
      ∑ k : Fin (n + m),
        ((((n + m - (k.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0)) • bf (ff k) := by
    rw [cartanRootHalfSum, hpos]
    exact complexOneRow_actual_halfSum h E bf ff T hr hnonneg hshort hanti ff.injective
  have hmapL (i : Fin n) : A (bf (ff (Fin.castAdd m i))) = bc (f i) := by
    rw [hleft]
    exact nonnegativeHeightBasis_map_plane ef ec A ηf η hp hep (f i)
  have hmapR (j : Fin m) : A (bf (ff (Fin.natAdd n j))) = 0 := by
    rw [hright]
    exact nonnegativeHeightBasis_map_zero ef A ηf hz (g j)
  rw [hsum, map_sum, Fin.sum_univ_add]
  simp only [map_smul, hmapL, hmapR, smul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_castAdd]
  have hnat : n + m - (i.val + 1) = n - (i.val + 1) + m := by have := i.isLt; omega
  rw [hnat, Nat.cast_add]

end Cartan
end ClassicalFPP.SectionSix
