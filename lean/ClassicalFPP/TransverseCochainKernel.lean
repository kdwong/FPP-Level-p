import ClassicalFPP.MixedLieCochain
import Mathlib.LinearAlgebra.Multilinear.Curry

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

private theorem exists_partitionedTuple (L : Submodule ℂ W) {a c : ℕ} (v : Fin (a + c) → W)
    (hc : outsideCount L v = c) :
    ∃ (e : Equiv.Perm (Fin (a + c))) (x : Fin a → L) (y : Fin c → W),
      v ∘ e = Fin.append (L.subtype ∘ x) y := by
  classical
  let P (i : Fin (a + c)) := v i ∈ L
  have hP : Fintype.card {i // ¬P i} = c := (outsideCount_eq_card L v).symm.trans hc
  have hQ : Fintype.card {i // P i} = a := by
    have h := Fintype.card_subtype_compl P
    have hle := Fintype.card_subtype_le P
    rw [hP, Fintype.card_fin] at h
    rw [Fintype.card_fin] at hle
    omega
  let p := (Fintype.equivFinOfCardEq hP).symm
  let q := (Fintype.equivFinOfCardEq hQ).symm
  let e : Equiv.Perm (Fin (a + c)) :=
    finSumFinEquiv.symm.trans ((q.sumCongr p).trans (Equiv.sumCompl P))
  let x (i : Fin a) : L := ⟨v (q i).val, (q i).property⟩
  let y (j : Fin c) : W := v (p j).val
  refine ⟨e, x, y, ?_⟩
  funext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Fin.append_left, Function.comp_apply, e, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rfl
  · simp only [Fin.append_right, Function.comp_apply, e, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    rfl

theorem mixed_tuple_of_quotient_representatives (L : Submodule ℂ W)
    (s : (W ⧸ L) →ₗ[ℂ] W) (hs : ∀ y, L.mkQ (s y) = y)
    {a c : ℕ} (f : Cochain W V (a + c))
    (hf : f ∈ transverseCochainFiltration L (a + c) c)
    (x : Fin a → L) (y : Fin c → W) :
    f (Fin.append (L.subtype ∘ x) y) =
      f (Fin.append (L.subtype ∘ x) (fun j ↦ s (L.mkQ (y j)))) := by
  classical
  let g : MultilinearMap ℂ (fun _ : Fin c ↦ W) V :=
    (MultilinearMap.currySum
      ((f.domDomCongr finSumFinEquiv.symm).toMultilinearMap)) (L.subtype ∘ x)
  have hG (z : Fin c → W) : g z = f (Fin.append (L.subtype ∘ x) z) := by
    change f ((Sum.elim (L.subtype ∘ x) z) ∘ finSumFinEquiv.symm) = _
    congr 1
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  have hcongr (z : Fin c → W) (j : Fin c) :
      g z = g (Function.update z j (s (L.mkQ (z j)))) := by
    let r := z j - s (L.mkQ (z j))
    have hr : r ∈ L := (Submodule.Quotient.mk_eq_zero L).mp (by
      change L.mkQ (z j - s (L.mkQ (z j))) = 0
      rw [map_sub, hs, sub_self])
    have he : z j = r + s (L.mkQ (z j)) := (sub_add_cancel _ _).symm
    have hz : g (Function.update z j r) = 0 := by
      rw [hG]
      apply hf
      rw [outsideCount_append_of_mem L (L.subtype ∘ x) _ (fun i ↦ (x i).property)]
      exact outsideCount_lt_length_of_mem L _ j (by rw [Function.update_self]; exact hr)
    calc
      _ = g (Function.update z j (r + s (L.mkQ (z j)))) := by rw [← he, Function.update_eq_self]
      _ = _ := by rw [g.map_update_add, hz, zero_add]
  have hreplace : ∀ t : Finset (Fin c), ∀ z : Fin c → W,
      g z = g (fun j ↦ if j ∈ t then s (L.mkQ (z j)) else z j) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro z; simp
    | @insert j t hj ih =>
      intro z
      rw [hcongr z j, ih]
      congr 1
      funext k
      by_cases hk : k = j
      · subst k
        simp [hj]
      · simp [hk]
  have h := hreplace Finset.univ y
  simpa only [Finset.mem_univ, if_true, hG] using h

/-- Restriction to nilpotent and transverse blocks has kernel equal to the
next filtration term when the first block is the whole filtered subspace. -/
theorem mem_next_transverseCochainFiltration_iff
    (L : Submodule ℂ W) (s : (W ⧸ L) →ₗ[ℂ] W) (hs : ∀ y, L.mkQ (s y) = y)
    {a c : ℕ} {f : Cochain W V (a + c)}
    (hf : f ∈ transverseCochainFiltration L (a + c) c) :
    f ∈ transverseCochainFiltration L (a + c) (c + 1) ↔
      mixedCochainRestriction L.subtype s a c f = 0 := by
  constructor
  · exact mixedCochainRestriction_eq_zero L.subtype s a c L (fun x ↦ x.property)
  · intro hz v hv
    by_cases hc : outsideCount L v < c
    · exact hf v hc
    have hc' : outsideCount L v = c := by omega
    obtain ⟨e, x, y, he⟩ := exists_partitionedTuple L v hc'
    rw [f.map_congr_perm v e, he, mixed_tuple_of_quotient_representatives L s hs f hf x y]
    have h := congrArg (fun g : Cochain L ((⋀[ℂ]^c (W ⧸ L)) →ₗ[ℂ] V) a ↦
      g x (exteriorPower.ιMulti ℂ c (fun j ↦ L.mkQ (y j)))) hz
    rw [mixedCochainRestriction_apply] at h
    exact (congrArg (fun z ↦ (Equiv.Perm.sign e) • z) h).trans (smul_zero _)

/-- Mixed restriction embeds a successive transverse quotient into the
ordinary cochains with exterior-power coefficients. -/
theorem transverseCochainGradeRestriction_injective
    (L : Submodule ℂ W) (s : (W ⧸ L) →ₗ[ℂ] W) (hs : ∀ y, L.mkQ (s y) = y)
    (a c : ℕ) :
    Function.Injective (transverseCochainGradeRestriction (V := V) L.subtype s a c L
      (fun x ↦ x.property)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ z
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (mem_next_transverseCochainFiltration_iff L s hs f.property).mpr hz

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- In the presence of horizontal arguments, it suffices to restrict the first
block to a complement of the horizontal subspace inside the filtered subspace. -/
theorem mem_next_transverseCochainFiltration_iff_of_horizontal
    (H L : Submodule ℂ W) (i : N →ₗ[ℂ] L) (r : L →ₗ[ℂ] N)
    (hr : ∀ x : L, (x : W) - (i (r x) : W) ∈ H)
    (s : (W ⧸ L) →ₗ[ℂ] W) (hs : ∀ y, L.mkQ (s y) = y)
    {a c : ℕ} {f : Cochain W V (a + c)}
    (hf : f ∈ transverseCochainFiltration L (a + c) c)
    (hhor : ∀ (v : Fin (a + c) → W) (k : Fin (a + c)), v k ∈ H → f v = 0) :
    f ∈ transverseCochainFiltration L (a + c) (c + 1) ↔
      mixedCochainRestriction (L.subtype.comp i) s a c f = 0 := by
  constructor
  · exact mixedCochainRestriction_eq_zero (L.subtype.comp i) s a c L (fun x ↦ (i x).property)
  · intro hz
    apply (mem_next_transverseCochainFiltration_iff L s hs hf).mpr
    apply AlternatingMap.ext
    intro x
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro y
    change mixedCochainRestriction L.subtype s a c f x (exteriorPower.ιMulti ℂ c y) = 0
    rw [mixedCochainRestriction_apply]
    let ev : MultilinearMap ℂ (fun _ : Fin c ↦ W) V →ₗ[ℂ] V :=
      { toFun := fun q ↦ q (s ∘ y)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let g : MultilinearMap ℂ (fun _ : Fin a ↦ L) V :=
      (ev.compMultilinearMap (MultilinearMap.currySum
        ((f.domDomCongr finSumFinEquiv.symm).toMultilinearMap))).compLinearMap
          (fun _ ↦ L.subtype)
    have hG (z : Fin a → L) : g z = f (Fin.append (L.subtype ∘ z) (s ∘ y)) := by
      change f ((Sum.elim (L.subtype ∘ z) (s ∘ y)) ∘ finSumFinEquiv.symm) = _
      congr 1
      funext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    have hcongr (z : Fin a → L) (k : Fin a) :
        g z = g (Function.update z k (i (r (z k)))) := by
      let d := z k - i (r (z k))
      have hd : g (Function.update z k d) = 0 := by
        rw [hG]
        apply hhor _ (k.castAdd c)
        rw [Fin.append_left]
        change ((Function.update z k d) k : W) ∈ H
        rw [Function.update_self]
        exact hr (z k)
      have he : z k = d + i (r (z k)) := (sub_add_cancel _ _).symm
      calc
        _ = g (Function.update z k (d + i (r (z k)))) := by rw [← he, Function.update_eq_self]
        _ = _ := by rw [g.map_update_add, hd, zero_add]
    have hreplace : ∀ t : Finset (Fin a), ∀ z : Fin a → L,
        g z = g (fun k ↦ if k ∈ t then i (r (z k)) else z k) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => intro z; simp
      | @insert k t hk ih =>
        intro z
        rw [hcongr z k, ih]
        congr 1
        funext l
        by_cases hl : l = k
        · subst l
          simp [hk]
        · simp [hl]
    have he : g x = g (i ∘ r ∘ x) := by
      simpa only [Finset.mem_univ, if_true, Function.comp_def] using hreplace Finset.univ x
    rw [← hG, he, hG]
    have h := congrArg (fun q : Cochain N ((⋀[ℂ]^c (W ⧸ L)) →ₗ[ℂ] V) a ↦
      q (r ∘ x) (exteriorPower.ιMulti ℂ c y)) hz
    rw [mixedCochainRestriction_apply] at h
    exact h

end ClassicalFPP.LieCochain
