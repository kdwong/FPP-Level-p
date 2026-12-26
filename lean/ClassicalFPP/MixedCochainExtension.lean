import ClassicalFPP.MixedLieCochain
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Contraction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {W N T V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup V] [Module ℂ V]

variable (p : W →ₗ[ℂ] N) (q : W →ₗ[ℂ] T) (a c : ℕ)

/-- Alternating extension of a mixed cochain along two complementary projections. -/
def mixedCochainExtension (g : Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V) a) : Cochain W V (a + c) :=
  (TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv g)).compAlternatingMap
    ((((exteriorPower.ιMulti ℂ a).compLinearMap p).domCoprod
      ((exteriorPower.ιMulti ℂ c).compLinearMap q)).domDomCongr finSumFinEquiv)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem splitExterior_apply
    (i : N →ₗ[ℂ] W) (j : T →ₗ[ℂ] W)
    (hpi : ∀ x, p (i x) = x) (hpj : ∀ y, p (j y) = 0)
    (_hqi : ∀ x, q (i x) = 0) (hqj : ∀ y, q (j y) = y)
    (x : Fin a → N) (y : Fin c → T) :
    (((exteriorPower.ιMulti ℂ a).compLinearMap p).domCoprod
      ((exteriorPower.ιMulti ℂ c).compLinearMap q)) (Sum.elim (i ∘ x) (j ∘ y)) =
      exteriorPower.ιMulti ℂ a x ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ c y := by
  classical
  let A := (exteriorPower.ιMulti ℂ a).compLinearMap p
  let B := (exteriorPower.ιMulti ℂ c).compLinearMap q
  let v := Sum.elim (i ∘ x) (j ∘ y)
  let e : Equiv.Perm.ModSumCongr (Fin a) (Fin c) := Quotient.mk'' 1
  have hzero (σ : Equiv.Perm.ModSumCongr (Fin a) (Fin c)) (hσ : σ ≠ e) :
      AlternatingMap.domCoprod.summand A B σ v = 0 := by
    induction σ using Quotient.inductionOn' with | _ σ
    have hc : ∃ k l, σ (Sum.inl k) = Sum.inr l := by
      by_contra h
      have hm : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨k, rfl⟩
        cases he : σ (Sum.inl k) with
        | inl l => exact ⟨l, rfl⟩
        | inr l => exact (h ⟨k, l, he⟩).elim
      have hm := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
      apply hσ
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      simpa only [mul_one] using (Equiv.Perm.sumCongrHom (Fin a) (Fin c)).range.inv_mem hm
    obtain ⟨k, l, hkl⟩ := hc
    have hA : A (fun k ↦ v (σ (Sum.inl k))) = 0 := by
      change exteriorPower.ιMulti ℂ a (fun k ↦ p (v (σ (Sum.inl k)))) = 0
      apply (exteriorPower.ιMulti ℂ a).map_coord_zero k
      simp only [hkl, v, Sum.elim_inr, Function.comp_apply, hpj]
    rw [AlternatingMap.domCoprod.summand_mk'']
    change Equiv.Perm.sign σ •
      (A (fun k ↦ v (σ (Sum.inl k))) ⊗ₜ[ℂ] B (fun k ↦ v (σ (Sum.inr k)))) = 0
    rw [hA, TensorProduct.zero_tmul, smul_zero]
  change (A.domCoprod B) v = _
  simp only [AlternatingMap.domCoprod_apply, _root_.sum_apply]
  rw [Finset.sum_eq_single e]
  · change AlternatingMap.domCoprod.summand A B (Quotient.mk'' 1) v = _
    rw [AlternatingMap.domCoprod.summand_mk'']
    simp only [Equiv.Perm.sign_one, one_smul, MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply]
    change exteriorPower.ιMulti ℂ a (fun k ↦ p (i (x k))) ⊗ₜ[ℂ]
      exteriorPower.ιMulti ℂ c (fun k ↦ q (j (y k))) = _
    simp only [hpi, hqj]
  · intro σ _ hσ
    exact hzero σ hσ
  · intro he
    exact (he (Finset.mem_univ e)).elim

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- With complementary projections, mixed restriction is split surjective. -/
theorem mixedCochainRestriction_extension
    (i : N →ₗ[ℂ] W) (j : T →ₗ[ℂ] W)
    (hpi : ∀ x, p (i x) = x) (hpj : ∀ y, p (j y) = 0)
    (hqi : ∀ x, q (i x) = 0) (hqj : ∀ y, q (j y) = y)
    (g : Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V) a) :
    mixedCochainRestriction i j a c (mixedCochainExtension p q a c g) = g := by
  apply AlternatingMap.ext
  intro x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro y
  change mixedCochainRestriction i j a c (mixedCochainExtension p q a c g) x
    (exteriorPower.ιMulti ℂ c y) = g x (exteriorPower.ιMulti ℂ c y)
  rw [mixedCochainRestriction_apply]
  have hv : (Fin.append (i ∘ x) (j ∘ y)) ∘ finSumFinEquiv = Sum.elim (i ∘ x) (j ∘ y) := by
    funext k
    cases k <;> simp
  change TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv g)
    ((((exteriorPower.ιMulti ℂ a).compLinearMap p).domCoprod
      ((exteriorPower.ιMulti ℂ c).compLinearMap q))
      ((Fin.append (i ∘ x) (j ∘ y)) ∘ finSumFinEquiv)) = _
  rw [hv, splitExterior_apply p q a c i j hpi hpj hqi hqj]
  rw [TensorProduct.lift.tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the second projection kills the filtered subspace, the alternating
extension belongs to the required transverse filtration term. -/
theorem mixedCochainExtension_mem_filtration (L : Submodule ℂ W)
    (hq : ∀ x ∈ L, q x = 0) (g : Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V) a) :
    mixedCochainExtension p q a c g ∈ transverseCochainFiltration L (a + c) c := by
  classical
  intro v hv
  let A := (exteriorPower.ιMulti ℂ a).compLinearMap p
  let B := (exteriorPower.ιMulti ℂ c).compLinearMap q
  have hz : (A.domCoprod B) (v ∘ finSumFinEquiv) = 0 := by
    simp only [AlternatingMap.domCoprod_apply, _root_.sum_apply]
    apply Finset.sum_eq_zero
    intro σ _
    induction σ using Quotient.inductionOn' with | _ σ
    have hk : ∃ k : Fin c, v (finSumFinEquiv (σ (Sum.inr k))) ∈ L := by
      by_contra h
      let z : Fin c → {k : Fin (a + c) // v k ∉ L} :=
        fun k ↦ ⟨finSumFinEquiv (σ (Sum.inr k)), fun hk ↦ h ⟨k, hk⟩⟩
      have hi : Function.Injective z := by
        intro k l he
        exact Sum.inr_injective (σ.injective (finSumFinEquiv.injective (congrArg Subtype.val he)))
      have hc : c ≤ outsideCount L v := by
        rw [outsideCount_eq_card]
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective z hi
      omega
    obtain ⟨k, hk⟩ := hk
    have hB : B (fun k ↦ v (finSumFinEquiv (σ (Sum.inr k)))) = 0 := by
      change exteriorPower.ιMulti ℂ c (fun k ↦ q (v (finSumFinEquiv (σ (Sum.inr k))))) = 0
      exact (exteriorPower.ιMulti ℂ c).map_coord_zero k (hq _ hk)
    rw [AlternatingMap.domCoprod.summand_mk'']
    change Equiv.Perm.sign σ •
      (A (fun k ↦ v (finSumFinEquiv (σ (Sum.inl k)))) ⊗ₜ[ℂ]
        B (fun k ↦ v (finSumFinEquiv (σ (Sum.inr k))))) = 0
    rw [hB, TensorProduct.tmul_zero, smul_zero]
  change TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv g)
    ((A.domCoprod B) (v ∘ finSumFinEquiv)) = 0
  rw [hz, map_zero]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The extension is horizontal for every subspace killed by both projections. -/
theorem mixedCochainExtension_horizontal (H : Submodule ℂ W)
    (hp : ∀ x ∈ H, p x = 0) (hq : ∀ x ∈ H, q x = 0)
    (g : Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V) a)
    (v : Fin (a + c) → W) (k : Fin (a + c)) (hk : v k ∈ H) :
    mixedCochainExtension p q a c g v = 0 := by
  classical
  let A := (exteriorPower.ιMulti ℂ a).compLinearMap p
  let B := (exteriorPower.ιMulti ℂ c).compLinearMap q
  have hz : (A.domCoprod B) (v ∘ finSumFinEquiv) = 0 := by
    simp only [AlternatingMap.domCoprod_apply, _root_.sum_apply]
    apply Finset.sum_eq_zero
    intro σ _
    induction σ using Quotient.inductionOn' with | _ σ
    rw [AlternatingMap.domCoprod.summand_mk'']
    change Equiv.Perm.sign σ •
      (A (fun l ↦ v (finSumFinEquiv (σ (Sum.inl l)))) ⊗ₜ[ℂ]
        B (fun l ↦ v (finSumFinEquiv (σ (Sum.inr l))))) = 0
    cases he : σ.symm (finSumFinEquiv.symm k) with
    | inl l =>
      have he' : finSumFinEquiv (σ (Sum.inl l)) = k := by rw [← he]; simp
      have hA : A (fun l ↦ v (finSumFinEquiv (σ (Sum.inl l)))) = 0 := by
        apply (exteriorPower.ιMulti ℂ a).map_coord_zero l
        simpa only [he'] using hp _ hk
      rw [hA, TensorProduct.zero_tmul, smul_zero]
    | inr l =>
      have he' : finSumFinEquiv (σ (Sum.inr l)) = k := by rw [← he]; simp
      have hB : B (fun l ↦ v (finSumFinEquiv (σ (Sum.inr l)))) = 0 := by
        apply (exteriorPower.ιMulti ℂ c).map_coord_zero l
        simpa only [he'] using hq _ hk
      rw [hB, TensorProduct.tmul_zero, smul_zero]
  change TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv g)
    ((A.domCoprod B) (v ∘ finSumFinEquiv)) = 0
  rw [hz, map_zero]

private theorem exists_sumEmbedding_crossing {n m n' m' : ℕ}
    (e : (Fin n ⊕ Fin m) ↪ (Fin n' ⊕ Fin m')) (h : n' < n) :
    ∃ i : Fin n, ∃ j : Fin m', e (Sum.inl i) = Sum.inr j := by
  classical
  by_contra! hcross
  have hleft (i : Fin n) : ∃ j : Fin n', e (Sum.inl i) = Sum.inl j := by
    cases hi : e (Sum.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j => exact (hcross i j hi).elim
  let f : Fin n → Fin n' := fun i ↦ Classical.choose (hleft i)
  have hf : Function.Injective f := by
    intro i j he
    apply Sum.inl_injective
    apply e.injective
    exact (Classical.choose_spec (hleft i)).trans
      ((congrArg Sum.inl he).trans (Classical.choose_spec (hleft j)).symm)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  exact (not_le_of_gt h) hcard

/-- On separated arguments of a different bidegree, a mixed alternating
extension vanishes. -/
theorem mixedCochainExtension_apply_off_bidegree
    {b d : ℕ} (h : a + c = b + d) (hab : a ≠ b)
    (i : N →ₗ[ℂ] W) (j : T →ₗ[ℂ] W)
    (hpj : ∀ y, p (j y) = 0) (hqi : ∀ x, q (i x) = 0)
    (φ : Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V) a) (x : Fin b → N) (y : Fin d → T) :
    mixedCochainExtension p q a c φ (Fin.append (i ∘ x) (j ∘ y) ∘ finCongr h) = 0 := by
  classical
  let E : (Fin a ⊕ Fin c) ≃ (Fin b ⊕ Fin d) :=
    finSumFinEquiv.trans ((finCongr h).trans finSumFinEquiv.symm)
  let z : Fin a ⊕ Fin c → W := Sum.elim (i ∘ x) (j ∘ y) ∘ E
  let A := (exteriorPower.ιMulti ℂ a).compLinearMap p
  let B := (exteriorPower.ιMulti ℂ c).compLinearMap q
  have hz : A.domCoprod B z = 0 := by
    simp only [AlternatingMap.domCoprod_apply, _root_.sum_apply]
    apply Finset.sum_eq_zero
    intro σ _
    induction σ using Quotient.inductionOn' with | _ σ
    rw [AlternatingMap.domCoprod.summand_mk'']
    change Equiv.Perm.sign σ •
      (A (fun k ↦ z (σ (Sum.inl k))) ⊗ₜ[ℂ] B (fun k ↦ z (σ (Sum.inr k)))) = 0
    let F := σ.trans E
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hdc : d < c := by omega
      let F' := (Equiv.sumComm (Fin c) (Fin a)).trans (F.trans (Equiv.sumComm (Fin b) (Fin d)))
      obtain ⟨k, l, hkl⟩ := exists_sumEmbedding_crossing F'.toEmbedding hdc
      have he : F (Sum.inr k) = Sum.inl l := by
        apply (Equiv.sumComm (Fin b) (Fin d)).injective
        exact hkl
      have hB : B (fun k ↦ z (σ (Sum.inr k))) = 0 := by
        apply (exteriorPower.ιMulti ℂ c).map_coord_zero k
        change q (Sum.elim (i ∘ x) (j ∘ y) (F (Sum.inr k))) = 0
        rw [he]
        exact hqi _
      rw [hB, TensorProduct.tmul_zero, smul_zero]
    · obtain ⟨k, l, hkl⟩ := exists_sumEmbedding_crossing F.toEmbedding hgt
      have hA : A (fun k ↦ z (σ (Sum.inl k))) = 0 := by
        apply (exteriorPower.ιMulti ℂ a).map_coord_zero k
        change p (Sum.elim (i ∘ x) (j ∘ y) (F (Sum.inl k))) = 0
        rw [show F (Sum.inl k) = Sum.inr l from hkl]
        exact hpj _
      rw [hA, TensorProduct.zero_tmul, smul_zero]
  have htuple :
      (Fin.append (i ∘ x) (j ∘ y) ∘ finCongr h) ∘ finSumFinEquiv = z := by
    have happend : Fin.append (i ∘ x) (j ∘ y) ∘ finSumFinEquiv =
        Sum.elim (i ∘ x) (j ∘ y) := by
      funext k
      cases k <;> simp
    funext k
    have he := congrFun happend (E k)
    simpa only [Function.comp_apply, z, E, Equiv.trans_apply, Equiv.apply_symm_apply] using he
  change TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv φ)
    ((A.domCoprod B) ((Fin.append (i ∘ x) (j ∘ y) ∘ finCongr h) ∘ finSumFinEquiv)) = 0
  rw [htuple, hz, map_zero]


/-- A cochain on a product of vector spaces is determined by its values
on separated tuples in all bidegrees. -/
theorem productCochain_ext_of_blocks {n : ℕ} {f g : Cochain (N × T) V n}
    (h : ∀ (b d : ℕ) (hbd : b + d = n) (x : Fin b → N) (y : Fin d → T),
      f (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr hbd.symm) =
      g (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr hbd.symm)) :
    f = g := by
  classical
  apply AlternatingMap.ext
  intro v
  let v₀ (i : Fin n) (b : Bool) : N × T := if b then ((v i).1, 0) else (0, (v i).2)
  have hsum : (fun i ↦ ∑ b : Bool, v₀ i b) = v := by
    funext i
    rw [Fintype.sum_bool]
    simp [v₀]
  rw [← hsum]
  change f.toMultilinearMap (fun i ↦ ∑ b : Bool, v₀ i b) =
    g.toMultilinearMap (fun i ↦ ∑ b : Bool, v₀ i b)
  rw [f.toMultilinearMap.map_sum, g.toMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro S _
  let L (i : Fin n) : Prop := S i = true
  let b := Fintype.card {i // L i}
  let d := Fintype.card {i // ¬L i}
  have hbd : b + d = n := by
    simpa only [Fintype.card_sum, Fintype.card_fin, b, d] using
      Fintype.card_congr (Equiv.sumCompl L)
  let l : Fin b ≃ {i // L i} := (Fintype.equivFinOfCardEq (show Fintype.card {i // L i} = b from rfl)).symm
  let r : Fin d ≃ {i // ¬L i} :=
    (Fintype.equivFinOfCardEq (show Fintype.card {i // ¬L i} = d from rfl)).symm
  let E : Fin (b + d) ≃ Fin n := finSumFinEquiv.symm.trans ((l.sumCongr r).trans (Equiv.sumCompl L))
  let σ : Equiv.Perm (Fin n) := (finCongr hbd.symm).trans E
  let x (i : Fin b) : N := (v (l i).val).1
  let y (j : Fin d) : T := (v (r j).val).2
  let z (i : Fin n) : N × T := v₀ i (S i)
  have he : z ∘ E = Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hl : S (l i).val = true := (l i).property
      simp only [Fin.append_left, Function.comp_apply, E, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl, x, z, v₀, hl, if_true]
    · have hr : S (r j).val ≠ true := (r j).property
      simp only [Fin.append_right, Function.comp_apply, E, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.sumCompl_apply_inr, y, z, v₀, if_neg hr]
  have hσ : z ∘ σ = Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr hbd.symm :=
    congrArg (fun U : Fin (b + d) → N × T ↦ U ∘ finCongr hbd.symm) he
  change f z = g z
  rw [f.map_congr_perm z σ, g.map_congr_perm z σ, hσ, h b d hbd x y]


/-- Projection of a cochain onto the component with the indicated
numbers of arguments from the two summands. -/
def productCochainBidegree {n b d : ℕ} (h : b + d = n)
    (f : Cochain (N × T) V n) : Cochain (N × T) V n :=
  (mixedCochainExtension (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T) b d
    (mixedCochainRestriction (LinearMap.inl ℂ N T) (LinearMap.inr ℂ N T) b d
      (f.domDomCongr (finCongr h.symm)))).domDomCongr (finCongr h)

theorem productCochainBidegree_apply_blocks {n b d : ℕ} (h : b + d = n)
    (f : Cochain (N × T) V n) (x : Fin b → N) (y : Fin d → T) :
    productCochainBidegree h f
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr h.symm) =
    f (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr h.symm) := by
  let i := LinearMap.inl ℂ N T
  let j := LinearMap.inr ℂ N T
  let G := mixedCochainRestriction i j b d (f.domDomCongr (finCongr h.symm))
  have he := mixedCochainRestriction_extension (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T)
    b d i j (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) G
  have hev := congrArg (fun F : Cochain N ((⋀[ℂ]^d T) →ₗ[ℂ] V) b ↦
    F x (exteriorPower.ιMulti ℂ d y)) he
  change mixedCochainRestriction i j b d
      (mixedCochainExtension (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T) b d G) x
      (exteriorPower.ιMulti ℂ d y) =
    mixedCochainRestriction i j b d (f.domDomCongr (finCongr h.symm)) x
      (exteriorPower.ιMulti ℂ d y) at hev
  rw [mixedCochainRestriction_apply, mixedCochainRestriction_apply] at hev
  change mixedCochainExtension (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T) b d G
      ((Fin.append (i ∘ x) (j ∘ y) ∘ finCongr h.symm) ∘ finCongr h) =
    f (Fin.append (i ∘ x) (j ∘ y) ∘ finCongr h.symm)
  have ht : (Fin.append (i ∘ x) (j ∘ y) ∘ finCongr h.symm) ∘ finCongr h =
      Fin.append (i ∘ x) (j ∘ y) := by
    funext k
    have hk : finCongr h.symm (finCongr h k) = k := Fin.ext rfl
    exact congrArg (Fin.append (i ∘ x) (j ∘ y)) hk
  rw [ht]
  exact hev

theorem productCochainBidegree_apply_other_blocks {n a c b d : ℕ}
    (hac : a + c = n) (hbd : b + d = n) (hne : a ≠ b)
    (f : Cochain (N × T) V n) (x : Fin b → N) (y : Fin d → T) :
    productCochainBidegree hac f
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr hbd.symm) = 0 := by
  let i := LinearMap.inl ℂ N T
  let j := LinearMap.inr ℂ N T
  let G := mixedCochainRestriction i j a c (f.domDomCongr (finCongr hac.symm))
  let h := hac.trans hbd.symm
  have ht : (Fin.append (i ∘ x) (j ∘ y) ∘ finCongr hbd.symm) ∘ finCongr hac =
      Fin.append (i ∘ x) (j ∘ y) ∘ finCongr h := by
    funext k
    have hk : finCongr hbd.symm (finCongr hac k) = finCongr h k := Fin.ext rfl
    exact congrArg (Fin.append (i ∘ x) (j ∘ y)) hk
  change mixedCochainExtension (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T) a c G
    ((Fin.append (i ∘ x) (j ∘ y) ∘ finCongr hbd.symm) ∘ finCongr hac) = 0
  rw [ht]
  exact mixedCochainExtension_apply_off_bidegree (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T)
    a c h hne i j (fun _ ↦ rfl) (fun _ ↦ rfl) G x y

/-- The sum of the bidegree projections is the identity on cochains of a
product. -/
theorem sum_productCochainBidegree {n : ℕ} (f : Cochain (N × T) V n) :
    (∑ k : {p // p ∈ Finset.antidiagonal n},
      productCochainBidegree (Finset.mem_antidiagonal.mp k.property) f) = f := by
  classical
  apply productCochain_ext_of_blocks
  intro b d hbd x y
  let t := Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ finCongr hbd.symm
  let eval : Cochain (N × T) V n →+ V :=
    ⟨⟨fun u ↦ u t, rfl⟩, fun _ _ ↦ rfl⟩
  change eval (∑ l : {p // p ∈ Finset.antidiagonal n}, _) = _
  rw [map_sum]
  let k : {p // p ∈ Finset.antidiagonal n} :=
    ⟨(b, d), Finset.mem_antidiagonal.mpr hbd⟩
  rw [Finset.sum_eq_single k]
  · exact productCochainBidegree_apply_blocks hbd f x y
  · intro l _ hl
    have hl' : l.val.1 + l.val.2 = n := Finset.mem_antidiagonal.mp l.property
    have hne : l.val.1 ≠ b := by
      intro he
      apply hl
      apply Subtype.ext
      apply Prod.ext he
      change l.val.2 = d
      omega
    exact productCochainBidegree_apply_other_blocks hl' hbd hne f x y
  · exact fun hnot ↦ (hnot (Finset.mem_univ k)).elim


private def postcomposeCochain {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {n : ℕ} (φ : Cochain W Y n) : (Y →ₗ[ℂ] V) →ₗ[ℂ] Cochain W V n where
  toFun f := f.compAlternatingMap φ
  map_add' f g := LinearMap.add_compAlternatingMap f g φ
  map_smul' z f := LinearMap.smul_compAlternatingMap f z φ

private def mixedCochainExtensionLinear :
    Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V) a →ₗ[ℂ] Cochain W V (a + c) := by
  let φ : Cochain W ((⋀[ℂ]^a N) ⊗[ℂ] (⋀[ℂ]^c T)) (a + c) :=
    ((((exteriorPower.ιMulti ℂ a).compLinearMap p).domCoprod
      ((exteriorPower.ιMulti ℂ c).compLinearMap q)).domDomCongr finSumFinEquiv)
  exact (postcomposeCochain (V := V) φ).comp
    ((TensorProduct.lift.equiv (RingHom.id ℂ) (⋀[ℂ]^a N) (⋀[ℂ]^c T) V).toLinearMap.comp
      exteriorPower.alternatingMapLinearEquiv.toLinearMap)

/-- The bidegrees of product cochains of total degree `n`. -/
abbrev ProductCochainIndex (n : ℕ) := {p // p ∈ Finset.antidiagonal n}

private abbrev ProductMixedCochain (n : ℕ) (k : ProductCochainIndex n) :=
  Cochain N ((⋀[ℂ]^k.val.2 T) →ₗ[ℂ] V) k.val.1

/-- Mixed restriction identifies product cochains with the family of
their mixed components. -/
def productMixedCochainEquiv (n : ℕ) :
    Cochain (N × T) V n ≃ₗ[ℂ] ((k : ProductCochainIndex n) → ProductMixedCochain (N := N) (T := T) (V := V) n k) := by
  classical
  let i := LinearMap.inl ℂ N T
  let j := LinearMap.inr ℂ N T
  let p := LinearMap.fst ℂ N T
  let q := LinearMap.snd ℂ N T
  let total (k : ProductCochainIndex n) : k.val.1 + k.val.2 = n :=
    Finset.mem_antidiagonal.mp k.property
  let restriction (k : ProductCochainIndex n) :
      Cochain (N × T) V n →ₗ[ℂ] ProductMixedCochain (N := N) (T := T) (V := V) n k :=
    (mixedCochainRestriction i j k.val.1 k.val.2).comp
      (AlternatingMap.domDomCongrₗ ℂ (finCongr (total k).symm)).toLinearMap
  let extension (k : ProductCochainIndex n) :
      ProductMixedCochain (N := N) (T := T) (V := V) n k →ₗ[ℂ] Cochain (N × T) V n :=
    (AlternatingMap.domDomCongrₗ ℂ (finCongr (total k))).toLinearMap.comp
      (mixedCochainExtensionLinear p q k.val.1 k.val.2)
  let F := LinearMap.pi restriction
  let G : ((k : ProductCochainIndex n) → ProductMixedCochain (N := N) (T := T) (V := V) n k) →ₗ[ℂ]
      Cochain (N × T) V n := ∑ k, (extension k).comp (LinearMap.proj k)
  refine { F with invFun := G, left_inv := ?_, right_inv := ?_ }
  · intro f
    change G (F f) = f
    simp only [G, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, F, LinearMap.pi_apply]
    exact sum_productCochainBidegree f
  · intro z
    funext k
    apply AlternatingMap.ext
    intro x
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro y
    let eval : ProductMixedCochain (N := N) (T := T) (V := V) n k →+ V :=
      ⟨⟨fun u ↦ u x (exteriorPower.ιMulti ℂ k.val.2 y), rfl⟩, fun _ _ ↦ rfl⟩
    change eval (restriction k (G z)) = eval (z k)
    simp only [G, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    have hEval (l : ProductCochainIndex n) :
        restriction k (extension l (z l)) x (exteriorPower.ιMulti ℂ k.val.2 y) =
        mixedCochainExtension p q l.val.1 l.val.2 (z l)
          (Fin.append (i ∘ x) (j ∘ y) ∘ finCongr ((total l).trans (total k).symm)) := by
      change mixedCochainRestriction i j k.val.1 k.val.2
        (((mixedCochainExtension p q l.val.1 l.val.2 (z l)).domDomCongr (finCongr (total l))).domDomCongr
          (finCongr (total k).symm)) x (exteriorPower.ιMulti ℂ k.val.2 y) = _
      rw [mixedCochainRestriction_apply]
      apply congrArg (mixedCochainExtension p q l.val.1 l.val.2 (z l))
      funext u
      exact congrArg (Fin.append (i ∘ x) (j ∘ y)) (Fin.ext rfl)
    rw [Finset.sum_eq_single k]
    · change restriction k (extension k (z k)) x (exteriorPower.ιMulti ℂ k.val.2 y) = _
      rw [hEval]
      have he := mixedCochainRestriction_extension p q k.val.1 k.val.2 i j
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (z k)
      have hev := congrArg (fun u : ProductMixedCochain (N := N) (T := T) (V := V) n k ↦
        u x (exteriorPower.ιMulti ℂ k.val.2 y)) he
      rw [mixedCochainRestriction_apply] at hev
      exact hev
    · intro l _ hl
      change restriction k (extension l (z l)) x (exteriorPower.ιMulti ℂ k.val.2 y) = 0
      rw [hEval]
      have hne : l.val.1 ≠ k.val.1 := by
        intro h
        apply hl
        apply Subtype.ext
        have h₁ := total l
        have h₂ := total k
        exact Prod.ext h (by omega)
      exact mixedCochainExtension_apply_off_bidegree p q l.val.1 l.val.2
        ((total l).trans (total k).symm) hne i j (fun _ ↦ rfl) (fun _ ↦ rfl) (z l) x y
    · exact fun hn ↦ (hn (Finset.mem_univ k)).elim


section ExternalTensor

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- The exterior product of alternating cochains, with tensor coefficients
and the first factor placed before the second. -/
def externalTensorCochain (f : Cochain N V a) (g : Cochain T D c) :
    Cochain (N × T) (V ⊗[ℂ] D) (a + c) :=
  mixedCochainExtension (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T) a c
    ((TensorProduct.curry (TensorProduct.map (exteriorPower.alternatingMapLinearEquiv f)
      (exteriorPower.alternatingMapLinearEquiv g))).compAlternatingMap (exteriorPower.ιMulti ℂ a))

/-- In the mixed bidegree of its two factors, the exterior product
evaluates to the tensor product of their values. -/
theorem externalTensorCochain_apply_append
    (f : Cochain N V a) (g : Cochain T D c) (x : Fin a → N) (y : Fin c → T) :
    externalTensorCochain a c f g
      (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j))) = f x ⊗ₜ[ℂ] g y := by
  let i := LinearMap.inl ℂ N T
  let j := LinearMap.inr ℂ N T
  let G := (TensorProduct.curry (TensorProduct.map (exteriorPower.alternatingMapLinearEquiv f)
    (exteriorPower.alternatingMapLinearEquiv g))).compAlternatingMap (exteriorPower.ιMulti ℂ a)
  have h : mixedCochainRestriction i j a c (externalTensorCochain a c f g) = G :=
    mixedCochainRestriction_extension (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T) a c
      i j (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) G
  have he := congrArg (fun z : Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V ⊗[ℂ] D) a ↦
    z x (exteriorPower.ιMulti ℂ c y)) h
  rw [mixedCochainRestriction_apply] at he
  exact he.trans (by simp only [G, LinearMap.compAlternatingMap_apply,
    TensorProduct.curry_apply, TensorProduct.map_tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti])

/-- The exterior product is linear on the tensor product of the two
cochain spaces. -/
def externalTensorCochainMap :
    Cochain N V a ⊗[ℂ] Cochain T D c →ₗ[ℂ] Cochain (N × T) (V ⊗[ℂ] D) (a + c) := by
  let L : (((⋀[ℂ]^a N) →ₗ[ℂ] V) ⊗[ℂ] ((⋀[ℂ]^c T) →ₗ[ℂ] D)) →ₗ[ℂ]
      (((⋀[ℂ]^a N) ⊗[ℂ] (⋀[ℂ]^c T)) →ₗ[ℂ] V ⊗[ℂ] D) :=
    TensorProduct.lift (TensorProduct.mapBilinear (RingHom.id ℂ)
      (⋀[ℂ]^a N) (⋀[ℂ]^c T) V D)
  exact (mixedCochainExtensionLinear (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T) a c).comp
    ((postcomposeCochain (exteriorPower.ιMulti ℂ a)).comp
      ((TensorProduct.lcurry (RingHom.id ℂ) (⋀[ℂ]^a N) (⋀[ℂ]^c T) (V ⊗[ℂ] D)).comp
        (L.comp (TensorProduct.map exteriorPower.alternatingMapLinearEquiv.toLinearMap
          exteriorPower.alternatingMapLinearEquiv.toLinearMap))))

@[simp] theorem externalTensorCochainMap_tmul (f : Cochain N V a) (g : Cochain T D c) :
    externalTensorCochainMap a c (f ⊗ₜ[ℂ] g) = externalTensorCochain a c f g := by
  simp only [externalTensorCochainMap, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lift.tmul]
  rfl

section FiniteDomain

variable [FiniteDimensional ℂ N] [FiniteDimensional ℂ T]

private local instance finiteExteriorCochainDomain {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (n : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^n U) :=
  Module.Finite.of_basis ((Module.finBasis ℂ U).exteriorPower n)

/-- For finite-dimensional domain spaces, the mixed component in a fixed
bidegree is the tensor product of the two cochain spaces. -/
def mixedTensorCochainEquiv :
    Cochain N V a ⊗[ℂ] Cochain T D c ≃ₗ[ℂ] Cochain N ((⋀[ℂ]^c T) →ₗ[ℂ] V ⊗[ℂ] D) a :=
  (TensorProduct.congr exteriorPower.alternatingMapLinearEquiv exteriorPower.alternatingMapLinearEquiv).trans
    ((homTensorHomEquiv ℂ (⋀[ℂ]^a N) (⋀[ℂ]^c T) V D).trans
      ((TensorProduct.lift.equiv (RingHom.id ℂ) (⋀[ℂ]^a N) (⋀[ℂ]^c T) (V ⊗[ℂ] D)).symm.trans
        exteriorPower.alternatingMapLinearEquiv.symm))

theorem mixedTensorCochainEquiv_tmul_apply
    (f : Cochain N V a) (g : Cochain T D c) (x : Fin a → N) (y : ⋀[ℂ]^c T) :
    mixedTensorCochainEquiv a c (f ⊗ₜ[ℂ] g) x y =
      f x ⊗ₜ[ℂ] exteriorPower.alternatingMapLinearEquiv g y := by
  simp only [mixedTensorCochainEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply,
    TensorProduct.lift.equiv_symm_apply, homTensorHomEquiv_apply,
     TensorProduct.homTensorHomMap_apply, TensorProduct.map_tmul,
     exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

theorem externalTensorCochainMap_eq_mixed :
    (externalTensorCochainMap (N := N) (T := T) (V := V) (D := D) a c) =
      (mixedCochainExtensionLinear (LinearMap.fst ℂ N T) (LinearMap.snd ℂ N T) a c).comp
        (mixedTensorCochainEquiv a c).toLinearMap := by
  apply TensorProduct.ext'
  intro f g
  rw [externalTensorCochainMap_tmul]
  have h :
      mixedTensorCochainEquiv a c (f ⊗ₜ[ℂ] g) =
        ((TensorProduct.curry (TensorProduct.map (exteriorPower.alternatingMapLinearEquiv f)
          (exteriorPower.alternatingMapLinearEquiv g))).compAlternatingMap
          (exteriorPower.ιMulti ℂ a)) := by
    apply AlternatingMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [mixedTensorCochainEquiv_tmul_apply]
    simp only [LinearMap.compAlternatingMap_apply, TensorProduct.curry_apply,
      TensorProduct.map_tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- Product cochains with tensor coefficients decompose into the tensors
of factor cochains in each bidegree. -/
def productTensorCochainEquiv (n : ℕ) :
    Cochain (N × T) (V ⊗[ℂ] D) n ≃ₗ[ℂ]
      ((k : ProductCochainIndex n) → Cochain N V k.val.1 ⊗[ℂ] Cochain T D k.val.2) :=
  (productMixedCochainEquiv (N := N) (T := T) (V := V ⊗[ℂ] D) n).trans
    (LinearEquiv.piCongrRight fun k ↦ (mixedTensorCochainEquiv k.val.1 k.val.2).symm)

/-- The component of a product cochain evaluates on the corresponding
ordered tuple of arguments from the two factors. -/
theorem productTensorCochainEquiv_apply_mixed {n : ℕ}
    (f : Cochain (N × T) (V ⊗[ℂ] D) n) (k : ProductCochainIndex n)
    (x : Fin k.val.1 → N) (y : Fin k.val.2 → T) :
    mixedTensorCochainEquiv k.val.1 k.val.2 (productTensorCochainEquiv n f k)
        x (exteriorPower.ιMulti ℂ k.val.2 y) =
      f (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘
        finCongr (Finset.mem_antidiagonal.mp k.property).symm) := by
  change mixedTensorCochainEquiv k.val.1 k.val.2
    ((mixedTensorCochainEquiv k.val.1 k.val.2).symm
      (productMixedCochainEquiv n f k)) x (exteriorPower.ιMulti ℂ k.val.2 y) = _
  rw [LinearEquiv.apply_symm_apply]
  exact mixedCochainRestriction_apply _ _ _ _ _ _ _

end FiniteDomain


end ExternalTensor

end ClassicalFPP.LieCochain
