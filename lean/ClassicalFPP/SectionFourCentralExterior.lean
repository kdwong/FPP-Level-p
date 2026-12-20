import ClassicalFPP.SectionFourCentralCharacters
import ClassicalFPP.ExteriorLieAction
import ClassicalFPP.ExteriorTangent

/-! The highest vector of the central exterior-power compact type. -/

noncomputable section
open Module Set Langlands.RealCoveringGroups ClassicalFPP.LieCochain
open scoped BigOperators Classical

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "W[" k "]" => (⋀[ℂ]^k (I → ℂ))
local notation "b[" k "]" => Basis.exteriorPower k (Pi.basisFun ℂ I)

/-- The diagonal infinitesimal weight of an exterior basis vector is the
sum of the coordinate weights indexed by its subset. -/
theorem exteriorMatrix_diagonal_basis (k : ℕ) (d : I → ℂ) (S : powersetCard I k) :
    exteriorAction (Matrix.diagonal d).toLin' k (b[k] S) =
      (∑ i ∈ S.val, d i) • b[k] S := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorAction_apply]
  let f := powersetCard.ofFinEmbEquiv.symm S
  have hd (i : I) : (Matrix.diagonal d).toLin' (Pi.basisFun ℂ I i) =
      d i • Pi.basisFun ℂ I i := by
    ext j
    simp [Matrix.diagonal_toLin', Pi.basisFun_apply, Pi.single_apply]
    split <;> simp_all
  change (∑ i : Fin k, exteriorPower.ιMulti ℂ k
    (Function.update (fun a ↦ Pi.basisFun ℂ I (f a)) i
      ((Matrix.diagonal d).toLin' (Pi.basisFun ℂ I (f i))))) = _
  simp_rw [hd, AlternatingMap.map_update_smul, Function.update_eq_self]
  rw [← Finset.sum_smul]
  have hS : Finset.univ.map f.toEmbedding = S.val := by
    have h := congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply S)
    simpa only [f, powersetCard.ofFinEmbEquiv_apply, powersetCard.val_ofFinEmb] using h
  rw [← hS, Finset.sum_map]
  rfl

/-- A downward-closed exterior basis subset is annihilated by every
strictly upper matrix unit. -/
theorem exteriorMatrix_upper_basis (k : ℕ) (S : powersetCard I k)
    (hS : ∀ a b : I, a < b → b ∈ S.val → a ∈ S.val)
    (a b : I) (hab : a < b) :
    exteriorAction (Matrix.single a b (1 : ℂ)).toLin' k (b[k] S) = 0 := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorAction_apply]
  let f := powersetCard.ofFinEmbEquiv.symm S
  have hset : Finset.univ.map f.toEmbedding = S.val := by
    have h := congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply S)
    simpa only [f, powersetCard.ofFinEmbEquiv_apply, powersetCard.val_ofFinEmb] using h
  have hunit (i : I) : (Matrix.single a b (1 : ℂ)).toLin' (Pi.basisFun ℂ I i) =
      if i = b then Pi.basisFun ℂ I a else 0 := by
    ext j
    by_cases hi : i = b
    · subst i
      simp [Matrix.toLin'_apply, Matrix.mulVec, Pi.basisFun_apply,
        Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [Matrix.toLin'_apply, Matrix.mulVec, Pi.basisFun_apply,
        Matrix.single_apply, hi, Ne.symm hi]
  apply Finset.sum_eq_zero
  intro i _
  change exteriorPower.ιMulti ℂ k (Function.update (fun j ↦ Pi.basisFun ℂ I (f j)) i
    ((Matrix.single a b (1 : ℂ)).toLin' (Pi.basisFun ℂ I (f i)))) = 0
  rw [hunit]
  by_cases hi : f i = b
  · rw [if_pos hi]
    have hb : b ∈ S.val := by rw [← hset]; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hset ▸ hS a b hab hb)
    change f j = a at hj
    have hji : j ≠ i := by intro h; subst j; exact hab.ne (hj.symm.trans hi)
    apply (exteriorPower.ιMulti ℂ k).map_eq_zero_of_eq (i := i) (j := j)
    · simp only [Function.update_self, Function.update_of_ne hji, hj]
    · exact hji.symm
  · rw [if_neg hi]
    exact (exteriorPower.ιMulti ℂ k).map_update_zero _ _

/-- The coordinate subset defining the highest exterior basis vector. -/
def centralExteriorSubset {n k : ℕ} (hk : k ≤ n) : powersetCard (Fin n) k :=
  ⟨Finset.univ.filter (fun i ↦ i.val < k), by
    rw [powersetCard.mem_iff, Fin.card_filter_val_lt, min_eq_right hk]⟩

/-- The standard highest vector in the k-th exterior power. -/
def centralExteriorHighestVector {n k : ℕ} (hk : k ≤ n) : ⋀[ℂ]^k (Fin n → ℂ) :=
  (Basis.exteriorPower k (Pi.basisFun ℂ (Fin n))) (centralExteriorSubset hk)

theorem centralExteriorHighestVector_ne_zero {n k : ℕ} (hk : k ≤ n) :
    centralExteriorHighestVector hk ≠ 0 :=
  (Basis.exteriorPower k (Pi.basisFun ℂ (Fin n))).ne_zero _

/-- The highest exterior vector has weight (1^k,0^(n-k)). -/
theorem centralExteriorHighestVector_diagonal {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℂ) :
    exteriorAction (Matrix.diagonal d).toLin' k (centralExteriorHighestVector hk) =
      (∑ i : Fin n, (if i.val < k then (1 : ℂ) else 0) * d i) • centralExteriorHighestVector hk := by
  rw [centralExteriorHighestVector, exteriorMatrix_diagonal_basis]
  congr 1
  simp [centralExteriorSubset, Finset.sum_filter, ite_mul]

theorem centralExteriorHighestVector_upper {n k : ℕ} (hk : k ≤ n)
    (a b : Fin n) (hab : a < b) :
    exteriorAction (Matrix.single a b (1 : ℂ)).toLin' k (centralExteriorHighestVector hk) = 0 := by
  apply exteriorMatrix_upper_basis k (centralExteriorSubset hk) ?_ a b hab
  intro a b hab hb
  simp only [centralExteriorSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact lt_trans hab hb

end ClassicalFPP.SectionFour
