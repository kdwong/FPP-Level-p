import ClassicalFPP.SelectedConstituentCommonSource
import ClassicalFPP.FixedEnvelopingLieRestriction
import ClassicalFPP.FiniteHermitianDualIso
import ClassicalFPP.HermitianTransposeCochains
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.RestrictedHermitianDualIrreducibility
import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.PairHermitianDualResolution
import Mathlib.LinearAlgebra.Trace

noncomputable section

set_option maxHeartbeats 1050000

open CategoryTheory CategoryTheory.Limits Opposite WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]

/-- In the compact category, composition and trace bound the space of
maps onto an irreducible projective type by its multiplicity space. -/
private theorem finite_and_finrank_compactHom_out_le_in
    {W M : Representations.{u} P} [FiniteDimensional ℂ W.V] [Projective W]
    [FiniteDimensional ℂ (W ⟶ M)] (hW : W.IsIrreducible) :
    Module.Finite ℂ (M ⟶ W) ∧ Module.finrank ℂ (M ⟶ W) ≤ Module.finrank ℂ (W ⟶ M) := by
  let t : (M ⟶ W) →ₗ[ℂ] Module.Dual ℂ (W ⟶ M) :=
    { toFun := fun f ↦
        { toFun := fun e ↦ LinearMap.trace ℂ W.V (linearMap (e ≫ f))
          map_add' := fun e₁ e₂ ↦ by rw [Preadditive.add_comp, linearMap_add, map_add]
          map_smul' := fun a e ↦ by simp }
      map_add' := fun f₁ f₂ ↦ by ext e; simp
      map_smul' := fun a f ↦ by ext e; simp }
  have ht : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).2
    intro f hf
    by_contra hn
    letI : Epi f := epi_of_surjective _ (surjective_of_nonzero_of_irreducible f hW hn)
    obtain ⟨e, he⟩ := Projective.factors (𝟙 W) f
    have hz := LinearMap.congr_fun hf e
    change LinearMap.trace ℂ W.V (linearMap (e ≫ f)) = 0 at hz
    rw [he, linearMap_id, LinearMap.trace_id] at hz
    letI : Nontrivial W.V := hW.1
    exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := W.V)).ne') hz
  exact ⟨FiniteDimensional.of_injective t ht,
    (LinearMap.finrank_le_finrank_of_injective ht).trans_eq Subspace.dual_finrank_eq⟩

/-- In a nondegenerate Hermitian module, every nonzero compact map from
an irreducible projective self-dual type pairs nontrivially with a
second compact map from that type. -/
theorem exists_nonzero_pairing_of_compact_map
    (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    {N T : Representations.{u} P} [FiniteDimensional ℂ T.V] [Projective T]
    (hT : T.IsIrreducible) (H : N.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate)
    (b : T.InvariantHermitianForm γ) (hb : b.toForm.Nondegenerate) (f : T ⟶ N) (hf : f ≠ 0) :
    ∃ (e : T ⟶ N) (t t' : T.V), H.toForm (linearMap e t) (linearMap f t') ≠ 0 := by
  let D := restrictedHermitianDualFunctor γ hB hP
  let bIso := T.finiteInvariantHermitianDualIso γ hB hP b hb
  let p := H.toDualMorphism hB hP ≫ D.map f.op ≫ bIso.inv
  have hp_eval (t : T.V) (v : N.V) : b.toForm t (linearMap p v) = H.toForm (linearMap f t) v := by
    let z := linearMap (H.toDualMorphism hB hP) v
    exact (T.finiteInvariantHermitianDualIso_inv_evaluation γ hB hP b hb
      (linearMap (D.map f.op) z) t).trans
        ((restrictedHermitianDualFunctor_evaluation γ hB hP f z t).trans
          (H.toDualMorphism_evaluation hB hP (linearMap f t) v))
  have hp : p ≠ 0 := by
    intro hz
    apply hf
    apply hom_ext
    ext t
    apply hH.1
    intro v
    simpa only [hz, linearMap_zero, LinearMap.zero_apply, map_zero] using (hp_eval t v).symm
  letI : Epi p := epi_of_surjective _ (surjective_of_nonzero_of_irreducible p hT hp)
  obtain ⟨e, he⟩ := Projective.factors (𝟙 T) p
  letI : Nontrivial T.V := hT.1
  obtain ⟨t, ht⟩ := exists_ne (0 : T.V)
  have hne : ∃ t', b.toForm t t' ≠ 0 := by
    by_contra! hzero
    exact ht (hb.1 t hzero)
  obtain ⟨t', ht'⟩ := hne
  refine ⟨e, t', t, fun hz ↦ ht' ?_⟩
  have hp' : linearMap p (linearMap e t') = t' :=
    LinearMap.congr_fun (congrArg linearMap he) t'
  rw [← hp', hp_eval]
  exact H.hermitian.eq_iff.mp hz

/-- A nonzero pairing with an enveloping translate of the prescribed
compact type detects the entire multiplicity in the selected quotient.
The two compact reference forms only identify the test types with their
Hermitian duals. -/
theorem compactMultiplicity_le_of_reverse_pairing
    {k : Type u} [LieRing k] [LieAlgebra ℂ k] {K : GKCoordinates B k} [K.Presentation]
    (j : k →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
    (ht : j.comp K.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (γ : PairConjugation P) (c : k ≃ₛₗ[starRingEnd ℂ] k)
    (hc : ∀ x, j (c x) = γ.lie (j x))
    (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
    {N S X : Representations.{u} P} (i : S ⟶ N) (hi : Function.Injective (linearMap i)) (q : S ⟶ X)
    (H : N.InvariantHermitianForm γ) (T W : Representations.{u} K)
    [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ W.V] [Projective T] [Projective W]
    (hT : T.IsIrreducible) (hW : W.IsIrreducible)
    (bT : T.InvariantHermitianForm (PairConjugation.restrictLie γ j hj ht ha c hc))
    (bW : W.InvariantHermitianForm (PairConjugation.restrictLie γ j hj ht ha c hc))
    (hbT : bT.toForm.Nondegenerate) (hbW : bW.toForm.Nondegenerate) :
    let R := restrictLieFunctor j ht ha
    ∀ [FiniteDimensional ℂ (W ⟶ R.obj X)],
      Function.Surjective (fun g : T ⟶ R.obj S ↦ g ≫ R.map i) →
      Function.Injective (fun g : T ⟶ R.obj S ↦ g ≫ R.map q) →
      (∀ f : W ⟶ R.obj N, f ≠ 0 →
        ∃ (e : T ⟶ R.obj N) (a : UniversalEnvelopingAlgebra ℂ g) (w : W.V) (t : T.V),
          H.toForm (linearMap e t)
            (UniversalEnvelopingAlgebra.lift ℂ N.action a (linearMap f w)) ≠ 0) →
      Module.finrank ℂ (W ⟶ R.obj N) ≤ Module.finrank ℂ (W ⟶ R.obj X) := by
  intro R hfin hfull hq htest
  let γK := PairConjugation.restrictLie γ j hj ht ha c hc
  let DK := restrictedHermitianDualFunctor γK hB hK
  let DP := restrictedHermitianDualFunctor γ hB hP
  let h := H.restrictLie j hj ht ha c hc
  let eT := T.finiteInvariantHermitianDualIso γK hB hK bT hbT
  let eW := W.finiteInvariantHermitianDualIso γK hB hK bW hbW
  let a := H.toDualMorphism hB hP ≫ DP.map i.op
  have ha_eval (v : N.V) (s : S.V) :
      restrictedHermitianEvaluation S γ hB hP (linearMap a v) s = H.toForm (linearMap i s) v := by
    exact (restrictedHermitianDualFunctor_evaluation γ hB hP i
      (linearMap (H.toDualMorphism hB hP) v) s).trans
        (H.toDualMorphism_evaluation hB hP (linearMap i s) v)
  let p (e : T ⟶ R.obj N) := R.map i ≫ h.toDualMorphism hB hK ≫ DK.map e.op ≫ eT.inv
  have hp_eval (e : T ⟶ R.obj N) (s : S.V) (t : T.V) :
      bT.toForm t (linearMap (p e) s) = H.toForm (linearMap e t) (linearMap i s) := by
    let z := linearMap (h.toDualMorphism hB hK) (linearMap (R.map i) s)
    exact (T.finiteInvariantHermitianDualIso_inv_evaluation γK hB hK bT hbT
      (linearMap (DK.map e.op) z) t).trans
        ((restrictedHermitianDualFunctor_evaluation γK hB hK e z t).trans
          (h.toDualMorphism_evaluation hB hK (linearMap e t) (linearMap (R.map i) s)))
  have hvanish (s : S.V) (hs : linearMap q s = 0) (e : T ⟶ R.obj N) (t : T.V) :
      H.toForm (linearMap e t) (linearMap i s) = 0 := by
    let u := kernelInclusion q
    obtain ⟨s₀, hs₀⟩ : s ∈ (linearMap u).range := by
      rw [range_kernelInclusion]
      exact hs
    let p₀ := R.map u ≫ p e
    have hp₀ : p₀ = 0 := by
      by_contra hp₀'
      letI : Epi p₀ := epi_of_surjective _ (surjective_of_nonzero_of_irreducible p₀ hT hp₀')
      obtain ⟨l, hl⟩ := Projective.factors (𝟙 T) p₀
      have hz : (l ≫ R.map u) ≫ R.map q = 0 := by
        rw [Category.assoc, ← R.map_comp, kernelInclusion_comp, Functor.map_zero, comp_zero]
      have hn : l ≫ R.map u = 0 := hq (hz.trans CategoryTheory.Limits.zero_comp.symm)
      have hident : (𝟙 T : T ⟶ T) = 0 := by
        simpa only [p₀, ← Category.assoc, hn, zero_comp] using hl.symm
      letI : Nontrivial T.V := hT.1
      obtain ⟨v, hv⟩ := exists_ne (0 : T.V)
      exact hv (LinearMap.congr_fun (congrArg linearMap hident) v)
    have hz : linearMap (p e) s = 0 := by
      rw [← hs₀]
      exact LinearMap.congr_fun (congrArg linearMap hp₀) s₀
    rw [← hp_eval, hz, map_zero]
  let qW : (W ⟶ R.obj S) →ₗ[ℂ] (W ⟶ R.obj X) :=
    { toFun := fun f ↦ f ≫ R.map q
      map_add' := fun f g ↦ by simp
      map_smul' := fun a f ↦ by simp }
  have hqW : Function.Injective qW := by
    apply (injective_iff_map_eq_zero qW).2
    intro f hf
    by_contra hn
    have hfi : f ≫ R.map i ≠ 0 := by
      intro hz
      apply hn
      apply hom_ext
      ext v
      apply hi
      exact (LinearMap.congr_fun (congrArg linearMap hz) v).trans (linearMap i).map_zero.symm
    obtain ⟨e, u, w, t, he⟩ := htest _ hfi
    let v := UniversalEnvelopingAlgebra.lift ℂ S.action u (linearMap f w)
    have hv : linearMap q v = 0 := by
      have hqw : linearMap q (linearMap f w) = 0 :=
        LinearMap.congr_fun (congrArg linearMap hf) w
      have hqv := enveloping_action_natural (linearMap q) (morphism_intertwines q).1 u (linearMap f w)
      exact hqv.trans ((congrArg (UniversalEnvelopingAlgebra.lift ℂ X.action u) hqw).trans
        (UniversalEnvelopingAlgebra.lift ℂ X.action u).map_zero)
    have hiv := enveloping_action_natural (linearMap i) (morphism_intertwines i).1 u (linearMap f w)
    exact he ((congrArg (H.toForm (linearMap e t)) hiv.symm).trans (hvanish v hv e t))
  letI : FiniteDimensional ℂ (W ⟶ R.obj S) := FiniteDimensional.of_injective qW hqW
  let Df (f : W ⟶ R.obj N) := f ≫ h.toDualMorphism hB hK ≫ DK.map (R.map i).op
  let t (f : W ⟶ R.obj N) :=
    restrictedHermitianTranspose γK hB hK (Df f) ≫ eW.inv
  have ht_inj : Function.Injective t := by
    intro f₁ f₂ he
    have hf : Df f₁ = Df f₂ := by
      apply (restrictedHermitianTransposeEquiv γK hB hK (X := W) (Y := R.obj S)).injective
      exact (cancel_mono eW.inv).mp he
    have hzero : Df (f₁ - f₂) = 0 :=
      (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr hf)
    by_contra hne
    obtain ⟨e, u, w, t₀, htest₀⟩ := htest (f₁ - f₂) (sub_ne_zero.mpr hne)
    obtain ⟨e₀, he₀⟩ := hfull e
    have hkill (v : W.V) : linearMap a (linearMap (f₁ - f₂) v) = 0 := by
      apply restrictedHermitianEvaluation_injective S γ hB hP
      ext s
      let z := linearMap (f₁ - f₂) v
      have heval := LinearMap.congr_fun (congrArg linearMap hzero) v
      have hh := congrArg (fun x ↦ restrictedHermitianEvaluation (R.obj S) γK hB hK x s) heval
      have hk := (restrictedHermitianDualFunctor_evaluation γK hB hK (R.map i)
        (linearMap (h.toDualMorphism hB hK) z) s).trans
          (h.toDualMorphism_evaluation hB hK (linearMap (R.map i) s) z)
      have hz : restrictedHermitianEvaluation (R.obj S) γK hB hK 0 s = 0 :=
        LinearMap.congr_fun (restrictedHermitianEvaluation (R.obj S) γK hB hK).map_zero s
      exact (ha_eval z s).trans (hk.symm.trans ((hh.trans hz).trans
        (LinearMap.congr_fun (restrictedHermitianEvaluation S γ hB hP).map_zero s).symm))
    have hz := enveloping_action_natural (linearMap a) (morphism_intertwines a).1
      u (linearMap (f₁ - f₂) w)
    rw [hkill, map_zero] at hz
    have ha₀ := ha_eval (UniversalEnvelopingAlgebra.lift ℂ N.action u
      (linearMap (f₁ - f₂) w)) (linearMap e₀ t₀)
    apply htest₀
    rw [← he₀]
    exact ha₀.symm.trans ((congrArg
      (fun x ↦ restrictedHermitianEvaluation S γ hB hP x (linearMap e₀ t₀)) hz).trans
        (LinearMap.congr_fun (restrictedHermitianEvaluation S γ hB hP).map_zero _))
  let tₗ : (W ⟶ R.obj N) →ₛₗ[starRingEnd ℂ] (R.obj S ⟶ W) :=
    { toFun := t
      map_add' := fun f g ↦ by
        have hsum : Df (f + g) = Df f + Df g := Preadditive.add_comp _ _ _ f g _
        unfold t
        rw [hsum, restrictedHermitianTranspose_add γK hB hK (Df f) (Df g),
          Preadditive.add_comp]
      map_smul' := fun z f ↦ by
        have hsmul : Df (z • f) = z • Df f := by simp only [Df, Linear.smul_comp]
        unfold t
        rw [hsmul, restrictedHermitianTranspose_smul γK hB hK z (Df f), Linear.smul_comp]
      }
  obtain ⟨hfinite, hd⟩ := finite_and_finrank_compactHom_out_le_in (M := R.obj S) hW
  letI : Module.Finite ℂ (R.obj S ⟶ W) := hfinite
  have ht_dim : Module.finrank ℂ (W ⟶ R.obj N) ≤ Module.finrank ℂ (R.obj S ⟶ W) := by
    refine Module.finrank_le_finrank_of_rank_le_rank ?_ (Module.rank_lt_aleph0 ℂ _)
    refine lift_rank_le_of_injective_injectiveₛ (starRingEnd ℂ) tₗ.toAddMonoidHom
      (starRingEnd ℂ).injective ht_inj (fun z f ↦ ?_)
    exact (tₗ.map_smulₛₗ (starRingEnd ℂ z) f).trans
      (congrArg (fun c : ℂ ↦ c • tₗ f) (starRingEnd_self_apply z))
  exact ht_dim.trans (hd.trans (LinearMap.finrank_le_finrank_of_injective hqW))

/-- The inverse image of a submodule along a morphism, with its maps to both modules. -/
theorem exists_inverseImage_pair {S W Y : Representations.{u} P}
    (a : W ⟶ Y) (i : S ⟶ Y) (hi : Function.Injective (linearMap i)) :
    ∃ (N : Representations.{u} P) (k : N ⟶ W) (c : N ⟶ S),
      Function.Injective (linearMap k) ∧ k ≫ a = c ≫ i ∧
      ∀ (w : W.V) (s : S.V), linearMap a w = linearMap i s →
        ∃ n, linearMap k n = w ∧ linearMap c n = s := by
  let p := cokernelProjection i
  let k := kernelInclusion (a ≫ p)
  have hk : k ≫ (a ≫ p) = 0 := kernelInclusion_comp _
  have hr : (linearMap (k ≫ a)).range ≤ (linearMap i).range := by
    rw [← ker_cokernelProjection i, LinearMap.range_le_ker_iff]
    exact congrArg linearMap ((Category.assoc _ _ _).trans hk)
  obtain ⟨c, hc⟩ := exists_factor_of_range_le i hi (k ≫ a) hr
  refine ⟨_, k, c, kernelInclusion_injective _, hc.symm, ?_⟩
  intro w s hs
  have hw : w ∈ (linearMap (a ≫ p)).ker := by
    change linearMap p (linearMap a w) = 0
    rw [hs]
    exact LinearMap.congr_fun (congrArg linearMap (comp_cokernelProjection i)) s
  rw [← range_kernelInclusion (a ≫ p)] at hw
  obtain ⟨n, hn⟩ := hw
  refine ⟨n, hn, hi ?_⟩
  calc
    linearMap i (linearMap c n) = linearMap a (linearMap k n) :=
      LinearMap.congr_fun (congrArg linearMap hc) n
    _ = linearMap i s := by rw [hn]; exact hs

/-- Restriction to a compact type can detect an irreducible subquotient of the
domain of a comparison. -/
theorem isPairSubquotient_of_compactHom_surjective
    {g' : Type u} [LieRing g'] [LieAlgebra ℂ g']
    {P' : GKCoordinates B g'} [P'.Presentation] (j₀ : g' →ₗ⁅ℂ⁆ g)
    (hj : j₀.comp P'.inclusion = P.inclusion)
    (ha₀ : (j₀.toLinearMap.rTensor B).comp P'.adjoint.coact = P.adjoint.coact.comp j₀.toLinearMap)
    {S W Y X : Representations.{u} P} (T : Representations.{u} P')
    (a : W ⟶ Y) (i : S ⟶ Y) (q : S ⟶ X)
    (hi : Function.Injective (linearMap i)) (hX : X.IsIrreducible)
    (hocc : ∃ j : T ⟶ (restrictLieFunctor j₀ hj ha₀).obj X, j ≠ 0)
    (ha : Function.Surjective (fun j : T ⟶ (restrictLieFunctor j₀ hj ha₀).obj W ↦ j ≫ (restrictLieFunctor j₀ hj ha₀).map a))
    (hq : Function.Surjective (fun j : T ⟶ (restrictLieFunctor j₀ hj ha₀).obj S ↦ j ≫ (restrictLieFunctor j₀ hj ha₀).map q)) :
    Representations.IsSubquotient X W := by
  obtain ⟨j, hj'⟩ := hocc
  obtain ⟨s, hs⟩ := hq j
  obtain ⟨w, hw⟩ := ha (s ≫ (restrictLieFunctor j₀ hj ha₀).map i)
  obtain ⟨v, hv⟩ : ∃ v : T.V, linearMap j v ≠ 0 := by
    by_contra! hz
    exact hj' (hom_ext (LinearMap.ext fun v ↦ hz v))
  obtain ⟨N, k, c, hk, _, hc⟩ := exists_inverseImage_pair a i hi
  have hvw : linearMap a (linearMap w v) = linearMap i (linearMap s v) := by
    exact LinearMap.congr_fun (congrArg linearMap hw) v
  obtain ⟨n, _, hn⟩ := hc (linearMap w v) (linearMap s v) hvw
  refine ⟨N, k, c ≫ q, hk, surjective_of_nonzero_of_irreducible _ hX ?_⟩
  intro hz
  apply hv
  exact (LinearMap.congr_fun (congrArg linearMap hs) v).symm.trans
    ((congrArg (linearMap q) hn.symm).trans (LinearMap.congr_fun (congrArg linearMap hz) n))

/-- The intersection of two submodules retains the entire compact multiplicity
of the second submodule wherever the first has the ambient multiplicity. -/
theorem exists_intersection_restrictLieHom_bijective
    {g' : Type u} [LieRing g'] [LieAlgebra ℂ g']
    {P' : GKCoordinates B g'} [P'.Presentation] (j : g' →ₗ⁅ℂ⁆ g)
    (hj : j.comp P'.inclusion = P.inclusion)
    (ha₀ : (j.toLinearMap.rTensor B).comp P'.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    {S W Y : Representations.{u} P} (a : W ⟶ Y) (i : S ⟶ Y)
    (ha : Function.Injective (linearMap a)) (hi : Function.Injective (linearMap i)) :
    let Res := restrictLieFunctor j hj ha₀
    ∃ (N : Representations.{u} P) (k : N ⟶ W) (c : N ⟶ S),
      Function.Injective (linearMap k) ∧ Function.Injective (linearMap c) ∧
      k ≫ a = c ≫ i ∧
      ∀ T : Representations.{u} P',
        Function.Surjective (fun w : T ⟶ Res.obj W ↦ w ≫ Res.map a) →
        Function.Bijective (fun n : T ⟶ Res.obj N ↦ n ≫ Res.map c) := by
  let Res := restrictLieFunctor j hj ha₀
  obtain ⟨N, k, c, hk, he, hpt⟩ := exists_inverseImage_pair a i hi
  have hkc (n : N.V) : linearMap a (linearMap k n) = linearMap i (linearMap c n) :=
    LinearMap.congr_fun (congrArg linearMap he) n
  have hc : Function.Injective (linearMap c) := by
    intro x y hxy
    apply hk
    apply ha
    rw [hkc, hkc, hxy]
  refine ⟨N, k, c, hk, hc, he, fun T hs ↦ ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply hom_ext
    ext v
    exact hc (LinearMap.congr_fun (congrArg linearMap hxy) v)
  · intro s
    obtain ⟨w, hw⟩ := hs (s ≫ Res.map i)
    have hr : (linearMap w).range ≤ (linearMap (Res.map k)).range := by
      rintro _ ⟨v, rfl⟩
      have h := LinearMap.congr_fun (congrArg linearMap hw) v
      obtain ⟨n, hn, _⟩ := hpt (linearMap w v) (linearMap s v) h
      exact ⟨n, hn⟩
    obtain ⟨n, hn⟩ := exists_factor_of_range_le (Res.map k) hk w hr
    refine ⟨n, hom_ext (LinearMap.ext fun v ↦ hi ?_)⟩
    calc
      linearMap i (linearMap c (linearMap n v)) =
          linearMap a (linearMap k (linearMap n v)) := (hkc _).symm
      _ = linearMap a (linearMap w v) :=
        congrArg (linearMap a) (LinearMap.congr_fun (congrArg linearMap hn) v)
      _ = linearMap i (linearMap s v) := LinearMap.congr_fun (congrArg linearMap hw) v

/-- A quotient injective on a compact multiplicity space preserves any
irreducible subquotient detected by that space. -/
theorem isPairSubquotient_quotient_of_restrictLieHom_injective
    {g' : Type u} [LieRing g'] [LieAlgebra ℂ g']
    {P' : GKCoordinates B g'} [P'.Presentation] (j : g' →ₗ⁅ℂ⁆ g)
    (hj : j.comp P'.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor B).comp P'.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    {S Y N X : Representations.{u} P} (T : Representations.{u} P') [Projective T]
    (i : S ⟶ Y) (r : S ⟶ X) (q : Y ⟶ N) (hi : Function.Injective (linearMap i))
    (hr : Function.Surjective (linearMap r)) (hX : X.IsIrreducible)
    (hocc : ∃ v : T ⟶ (restrictLieFunctor j hj ha).obj X, v ≠ 0)
    (hq : Function.Injective (fun w : T ⟶ (restrictLieFunctor j hj ha).obj Y ↦
      w ≫ (restrictLieFunctor j hj ha).map q)) :
    Representations.IsSubquotient X N := by
  let Res := restrictLieFunctor j hj ha
  let f := i ≫ q
  let k := kernelInclusion f
  have hzero : k ≫ r = 0 := by
    by_contra hz
    letI : Epi (Res.map (k ≫ r)) :=
      epi_of_surjective _ (surjective_of_nonzero_of_irreducible (k ≫ r) hX hz)
    obtain ⟨v, hv⟩ := hocc
    obtain ⟨w, hw⟩ := Projective.factors v (Res.map (k ≫ r))
    have hwi : (w ≫ Res.map k) ≫ Res.map i = 0 := by
      apply hq
      change ((w ≫ Res.map k) ≫ Res.map i) ≫ Res.map q = 0 ≫ Res.map q
      rw [Category.assoc, Category.assoc, ← Res.map_comp, ← Res.map_comp,
        show k ≫ i ≫ q = 0 from kernelInclusion_comp f, Functor.map_zero, comp_zero, zero_comp]
    letI : Mono (Res.map i) := mono_of_injective _ hi
    have hwk : w ≫ Res.map k = 0 :=
      (cancel_mono (Res.map i)).mp (hwi.trans CategoryTheory.Limits.zero_comp.symm)
    apply hv
    rw [Functor.map_comp, ← Category.assoc, hwk, zero_comp] at hw
    exact hw.symm
  let p := intertwinerToImage f
  have hker : (linearMap p).ker ≤ (linearMap r).ker := by
    rw [ker_intertwinerToImage, ← range_kernelInclusion]
    rintro _ ⟨s, rfl⟩
    exact LinearMap.congr_fun (congrArg linearMap hzero) s
  obtain ⟨e, he⟩ := exists_factor_of_kernel_le p (intertwinerToImage_surjective f) r hker
  refine ⟨_, ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines,
    e, Subtype.val_injective, ?_⟩
  intro x
  obtain ⟨s, hs⟩ := hr x
  exact ⟨linearMap p s, (LinearMap.congr_fun (congrArg linearMap he) s).trans hs⟩

variable (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => restrictedHermitianDualFunctor γ hB hP

/-- Exact restricted Hermitian duality carries subquotients to subquotients. -/
theorem restrictedHermitianDual_isPairSubquotient
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    {X Y : Representations.{u} P} (h : Representations.IsSubquotient X Y) :
    Representations.IsSubquotient ((D).obj (op X)) ((D).obj (op Y)) := by
  obtain ⟨S, i, q, hi, hq⟩ := h
  letI : Mono i := mono_of_injective i hi
  letI : Epi q := epi_of_surjective q hq
  letI : (D).PreservesMonomorphisms := Functor.preservesMonomorphisms_of_map_exact D
    (restrictedHermitianDualFunctor_map_exact γ hB hP l hl h₁)
  letI : (D).PreservesEpimorphisms := Functor.preservesEpimorphisms_of_map_exact D
    (restrictedHermitianDualFunctor_map_exact γ hB hP l hl h₁)
  let a := (D).map i.op
  let b := (D).map q.op
  obtain ⟨N, k, c, hk, _, hc⟩ := exists_inverseImage_pair a b (injective_of_mono b)
  refine ⟨N, k, c, hk, ?_⟩
  intro s
  obtain ⟨w, hw⟩ := surjective_of_epi a (linearMap b s)
  obtain ⟨n, _, hn⟩ := hc w s hw
  exact ⟨n, hn⟩

end ClassicalFPP.Representations
