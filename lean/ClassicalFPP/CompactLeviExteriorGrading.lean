import ClassicalFPP.OppositeInducedRadicalCohomology
import ClassicalFPP.CompactRadicalGradingTrace
import ClassicalFPP.CompactLeviQuotientSplit
import ClassicalFPP.CompactGrading
import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.SpectralPartEigenbasis

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain Module
open scoped TensorProduct ComplexConjugate BigOperators

set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B)
  [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => P.k.comap Q.u.incl
local notation "N" => Q.compactOppositeNilradical
local notation "H" => Q.compactLeviTangent hC
local notation "K" => Q.compactLieAtLeviGroup hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "W" => P.k ⧸ (H).toSubmodule
local notation "q" => (H).toSubmodule.mkQ
local notation "c" => quotientAdjointComodule (H) (K) (L) (Q.compactLeviTangentPair_adjoint hC hB) hB

private theorem oppositeConjugation_symm_coe (x : U) :
    ((Q.compactOppositeToPositiveConjugation.symm x : N) : 𝔤) =
      complexificationConjugation g₀ (x : 𝔤) := by
  have h := Q.compactOppositeToPositiveConjugation_apply
    (Q.compactOppositeToPositiveConjugation.symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, complexificationConjugation_involutive]

set_option maxHeartbeats 1100000 in
/-- In every exterior degree of the compact quotient the grading is
diagonalizable and each weight has absolute real part at most the trace
of the compact positive radical. The upper endpoint can occur only in degree `Q.degree`. -/
private theorem compactLeviQuotientExterior_grading_description (t : AlgebraicGroupLieAlgebra ℂ B)
    (ht : (K).inclusion t = Q.compactGradingElement) (n : ℕ) :
    letI := exteriorPowerComodule (c) n
    let A : Module.End ℂ (⋀[ℂ]^n W) := coactComponent (tangentFunctional B t)
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      (∀ z : ℂ, z.re < -(Q.compactRadicalTrace hC hB t).re → A.eigenspace z = ⊥) ∧
      (∀ z : ℂ, (Q.compactRadicalTrace hC hB t).re < z.re → A.eigenspace z = ⊥) ∧
      (∀ z : ℂ, (Q.compactRadicalTrace hC hB t).re ≤ z.re → n ≠ Q.degree → A.eigenspace z = ⊥) ∧
      (n = Q.degree → ∃ (J : Type u) (b : Basis J ℂ (⋀[ℂ]^n W)) (d : J → ℂ) (i : J),
        (∀ j, A (b j) = d j • b j) ∧
        d i = Q.compactRadicalTrace hC hB t ∧
        (∀ j, j ≠ i → (d j).re < (Q.compactRadicalTrace hC hB t).re) ∧
        ∃ v : Fin n → U, b i = exteriorPower.ιMulti ℂ n
          (fun k ↦ q (Q.compactRadicalCompactIncl (v k)))) := by
  classical
  let _ := Q.compactRadicalComodule hC hB
  let _ := (K).adjoint
  let _ := exteriorPowerComodule (c) n
  let G := quotientAdjointLieHom (H) ((L).inclusion t)
  have hGa (v : P.k) : G (q v) = q (Q.compactGradingAction v) := by
    change q ⁅(K).inclusion t, v⁆ = q (Q.compactGradingAction v)
    rw [ht] <;> rfl
  have hspec := exists_eigenbasis_of_spectral_part Q.compactGradingAction
    {z : ℂ | 0 < z.re} Q.compactRadicalSubspace Q.compactRadicalSubspace_eq_gradingPart
  obtain ⟨J, a, d, ha⟩ := hspec
  let bpos := a.map Q.compactPositiveRadicalSpaceEquiv.symm
  let e := Q.compactOppositeToPositiveConjugation
  let bneg : Basis J ℂ N := Basis.ofRepr
    ((e.trans bpos.repr).trans (Finsupp.mapRange.linearEquiv (starLinearEquiv ℂ)))
  have hbneg (j : J) : bneg j = e.symm (bpos j) := by
    apply bneg.repr.injective
    rw [Basis.repr_self]
    change Finsupp.single j 1 =
      Finsupp.mapRange.linearEquiv (starLinearEquiv ℂ)
        (bpos.repr (e (e.symm (bpos j))))
    simp [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  let ipos : U →ₗ[ℂ] P.k := Q.compactRadicalCompactIncl.toLinearMap
  have hpos (j : J) :
      Q.compactGradingAction (ipos (bpos j)) = d j • ipos (bpos j) :=
    (ha j).2
  have hneg (j : J) : Q.compactGradingAction (bneg j).val.val =
      -conj (d j) • (bneg j).val.val := by
    have hh := Q.conjugation_mem_gradingEigenspace
      ((Q.compactGradingEigenspace_eq_comap (d j)).le
        (Module.End.mem_eigenspace_iff.mpr (hpos j)))
    apply Module.End.mem_eigenspace_iff.mp
    apply (Q.compactGradingEigenspace_eq_comap _).ge
    change ((bneg j).val.val : 𝔤) ∈ Q.gradingAction.eigenspace (-conj (d j))
    rw [hbneg j, Q.oppositeConjugation_symm_coe]
    exact hh
  let F : Hom ℂ B U P.k := ⟨ipos, Q.compactRadicalComodule_inclusion hC hB⟩
  let Apos := coactComponent (tangentFunctional B t) (M := U)
  have hApos (j : J) : Apos (bpos j) = d j • bpos j := by
    apply Subtype.ext
    apply Subtype.ext
    have h := differential_natural t F (bpos j)
    change coactComponent (tangentFunctional B t) (ipos (bpos j)) = ipos (Apos (bpos j)) at h
    change LinearMap.tensorComponent (tangentFunctional B t)
      ((K).adjoint.coact (ipos (bpos j))) = _ at h
    rw [Q.compactLieAtLeviGroup_adjoint_differential, ht, ← show
      Q.compactGradingAction (ipos (bpos j)) = ⁅Q.compactGradingElement, ipos (bpos j)⁆ from rfl,
      hpos, ← map_smul] at h
    exact congrArg (fun x : P.k ↦ (x : 𝔤)) h.symm
  let b := (bpos.prod bneg).map (Q.compactLeviQuotientSplit hC)
  let wt : J ⊕ J → ℂ := Sum.elim d (fun j ↦ -conj (d j))
  have hwt (j : J ⊕ J) : G (b j) = wt j • b j := by
    cases j with
    | inl j =>
      have hb : b (.inl j) = q (ipos (bpos j)) := by
        simp [b, Basis.prod_apply, ipos]
      rw [hb, hGa, hpos, map_smul] <;> rfl
    | inr j =>
      have hb : b (.inr j) = q ((bneg j).val.val : P.k) := by
        simp [b, Basis.prod_apply]
      rw [hb, hGa, hneg, map_smul] <;> rfl
  let _ : Fintype J := FiniteDimensional.fintypeBasisIndex bpos
  let _ : LinearOrder (J ⊕ J) :=
    LinearOrder.lift' (Fintype.equivFin (J ⊕ J)) (Fintype.equivFin (J ⊕ J)).injective
  have hsum : (∑ j, min 0 (wt j).re) = -(Q.compactRadicalTrace hC hB t).re := by
    change (∑ j, min 0 (wt j).re) = -(LinearMap.trace ℂ U Apos).re
    rw [trace_eq_sum_of_eigenbasis Apos bpos d hApos, Complex.re_sum, Fintype.sum_sum_type,
      ← Finset.sum_neg_distrib]
    simp only [wt, Sum.elim_inl, Sum.elim_inr, Complex.neg_re, Complex.conj_re]
    have hdp (j : J) : 0 ≤ (d j).re := le_of_lt (ha j).1
    have hposMin (j : J) : min 0 (d j).re = 0 := min_eq_left (hdp j)
    have hnegMin (j : J) : min 0 (-(d j).re) = -(d j).re :=
      min_eq_right (neg_nonpos.mpr (hdp j))
    simp only [hposMin, hnegMin, Finset.sum_const_zero, zero_add]
  have he := exteriorAction_eigenspace_lower_bound G b wt hwt n
  rw [hsum] at he
  let E := b.exteriorPower n
  let wtE : Set.powersetCard (J ⊕ J) n → ℂ := fun S ↦ ∑ j ∈ S.val, wt j
  have hE (S : Set.powersetCard (J ⊕ J) n) : exteriorAction G n (E S) = wtE S • E S :=
    exteriorAction_eigenbasis G b wt hwt n S
  have htrace : (∑ j, max 0 (wt j).re) = (Q.compactRadicalTrace hC hB t).re := by
    change (∑ j, max 0 (wt j).re) = (LinearMap.trace ℂ U Apos).re
    rw [trace_eq_sum_of_eigenbasis Apos bpos d hApos, Complex.re_sum, Fintype.sum_sum_type]
    simp only [wt, Sum.elim_inl, Sum.elim_inr, Complex.neg_re, Complex.conj_re]
    have hposMax (j : J) : max 0 (d j).re = (d j).re := max_eq_right (le_of_lt (ha j).1)
    have hnegMax (j : J) : max 0 (-(d j).re) = 0 :=
      max_eq_left (neg_nonpos.mpr (le_of_lt (ha j).1))
    simp only [hposMax, hnegMax, Finset.sum_const_zero, add_zero]
  let m : J ⊕ J → ℝ := fun j ↦ max 0 (wt j).re
  have hbound (S : Set.powersetCard (J ⊕ J) n) :
      (wtE S).re ≤ (Q.compactRadicalTrace hC hB t).re := by
    have hle₁ : (∑ j ∈ S.val, (wt j).re) ≤ ∑ j ∈ S.val, m j :=
      Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
    have hle₂ : (∑ j ∈ S.val, m j) ≤ ∑ j, m j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S.val) fun _ _ _ ↦ le_max_left _ _
    simpa only [wtE, Complex.re_sum, m, htrace] using hle₁.trans hle₂
  let I : J ↪ J ⊕ J := ⟨Sum.inl, Sum.inl_injective⟩
  have hmaxSupport (S : Set.powersetCard (J ⊕ J) n)
      (hs : (Q.compactRadicalTrace hC hB t).re ≤ (wtE S).re) :
      S.val = Finset.univ.map I := by
    ext i
    cases i with
    | inl j =>
      have hj : Sum.inl j ∈ S.val := by
        by_contra h
        have hpos : 0 < ∑ i ∈ Finset.univ \ S.val, m i := by
          refine Finset.sum_pos' (fun _ _ ↦ le_max_left _ _) ⟨Sum.inl j, by simp [h], ?_⟩
          exact (ha j).1.trans_le (le_max_right _ _)
        have htotal := Finset.sum_sdiff (f := m) (Finset.subset_univ S.val)
        have hsub : (wtE S).re ≤ ∑ i ∈ S.val, m i := by
          rw [show (wtE S).re = ∑ i ∈ S.val, (wt i).re by simp [wtE, Complex.re_sum]]
          exact Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
        change (∑ i, m i) = _ at htrace
        linarith
      simpa [I, hj]
    | inr j =>
      have hj : Sum.inr j ∉ S.val := by
        intro h
        have hstrict : (∑ i ∈ S.val, (wt i).re) < ∑ i ∈ S.val, m i := by
          refine Finset.sum_lt_sum (fun _ _ ↦ le_max_right _ _) ⟨Sum.inr j, h, ?_⟩
          have hn : (wt (Sum.inr j)).re < 0 := by
            simpa only [wt, Sum.elim_inr, Complex.neg_re, Complex.conj_re] using
              neg_neg_of_pos (ha j).1
          exact hn.trans_le (le_max_left _ _)
        have hsub : (∑ i ∈ S.val, m i) ≤ ∑ i, m i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S.val) fun _ _ _ ↦
            le_max_left _ _
        change (∑ i, m i) = _ at htrace
        rw [show (wtE S).re = ∑ i ∈ S.val, (wt i).re by simp [wtE, Complex.re_sum]] at hs
        linarith
      simpa [I, hj]
  have hcard : Fintype.card J = Q.degree :=
    (Module.finrank_eq_card_basis bpos).symm.trans Q.compactRadical_finrank_eq_degree
  have hdegree (S : Set.powersetCard (J ⊕ J) n)
      (hs : (Q.compactRadicalTrace hC hB t).re ≤ (wtE S).re) : n = Q.degree := by
    calc
      n = S.val.card := S.property.symm
      _ = Fintype.card J := by rw [hmaxSupport S hs, Finset.card_map, Finset.card_univ]
      _ = Q.degree := hcard
  have hspec (z : ℂ) (hz : (exteriorAction G n).eigenspace z ≠ ⊥) :
      ∃ S, wtE S = z := by
    have hz' : (exteriorAction G n).HasEigenvalue z := hz
    rw [eq_toLin_diagonal_of_eigenbasis (exteriorAction G n) E wtE hE] at hz'
    exact (hasEigenvalue_toLin_diagonal_iff wtE E).mp hz'
  have hup (z : ℂ) (hz : (Q.compactRadicalTrace hC hB t).re < z.re) :
      (exteriorAction G n).eigenspace z = ⊥ := by
    by_contra hn
    obtain ⟨S, hS⟩ := hspec z hn
    exact (not_lt_of_ge (hS ▸ hbound S)) hz
  have htop (z : ℂ) (hz : (Q.compactRadicalTrace hC hB t).re ≤ z.re) (hn : n ≠ Q.degree) :
      (exteriorAction G n).eigenspace z = ⊥ := by
    by_contra hne
    obtain ⟨S, hS⟩ := hspec z hne
    exact hn (hdegree S (hS.symm ▸ hz))
  let X := relativeExteriorGKModule (H) (K) (L) (Q.compactLieAtLeviGroup_preservesBracket hC)
    (Q.compactLeviTangentPair_adjoint hC hB) hB (Q.compactLeviTangentPair_inclusion hC hB)
    (Q.compactLieAtLeviGroup_adjoint_differential hC) n
  have hX : exteriorAction G n = coactComponent (tangentFunctional B t) (M := ⋀[ℂ]^n W) := by
    have hc : X.coaction = exteriorPowerComodule (c) n :=
      (inferInstance : (L).Presentation).action_injective X.action_coaction
    have heq := X.differential t
    rw [hc] at heq
    exact heq
  rw [hX] at he hup htop
  refine ⟨he.1, he.2, hup, htop, ?_⟩
  intro hn
  let S₀ : Set.powersetCard (J ⊕ J) n :=
    ⟨Finset.univ.map I, by
      change (Finset.univ.map I).card = n
      rw [Finset.card_map, Finset.card_univ, hcard, hn]⟩
  have htrace₀ : wtE S₀ = Q.compactRadicalTrace hC hB t := by
    change (∑ j ∈ Finset.univ.map I, wt j) = LinearMap.trace ℂ U Apos
    rw [Finset.sum_map, trace_eq_sum_of_eigenbasis Apos bpos d hApos]
    rfl
  refine ⟨_, E, wtE, S₀, fun S ↦ hX ▸ hE S, htrace₀, ?_, ?_⟩
  · intro S hS
    apply lt_of_not_ge
    intro hge
    apply hS
    exact Subtype.ext (hmaxSupport S hge)
  · let e₀ := Set.powersetCard.ofFinEmbEquiv.symm S₀
    have hS (k : Fin n) : ∃ j : J, I j = e₀ k := by
      have hmem : e₀ k ∈ S₀.val :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₀ (e₀ k)).mp ⟨k, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
      exact ⟨j, hj⟩
    choose j hj using hS
    refine ⟨fun k ↦ bpos (j k), ?_⟩
    change b.exteriorPower n S₀ = _
    rw [exteriorPower.basis_apply]
    change exteriorPower.ιMulti ℂ n (b ∘ e₀) = _
    congr 1
    funext k
    rw [Function.comp_apply, ← hj k]
    simp [b, I, Basis.prod_apply, ipos]


/-- In the induction degree, the exterior grading has one basis
vector at the upper endpoint. All other basis vectors have strictly
smaller real grading. -/
theorem compactLeviQuotientExterior_exists_topGradeBasis_with_radical_tuple
    (t : AlgebraicGroupLieAlgebra ℂ B)
    (ht : (K).inclusion t = Q.compactGradingElement) :
    letI := exteriorPowerComodule (c) Q.degree
    let A : Module.End ℂ (⋀[ℂ]^Q.degree W) := coactComponent (tangentFunctional B t)
    ∃ (J : Type u) (b : Basis J ℂ (⋀[ℂ]^Q.degree W)) (d : J → ℂ) (i : J),
      (∀ j, A (b j) = d j • b j) ∧
      d i = Q.compactRadicalTrace hC hB t ∧
      (∀ j, j ≠ i → (d j).re < (Q.compactRadicalTrace hC hB t).re) ∧
      ∃ v : Fin Q.degree → U, b i = exteriorPower.ιMulti ℂ Q.degree
        (fun k ↦ q (Q.compactRadicalCompactIncl (v k))) := by
  exact (Q.compactLeviQuotientExterior_grading_description hC hB t ht Q.degree).2.2.2.2 rfl

/-- In the induction degree, the exterior grading has one basis
vector at the upper endpoint. All other basis vectors have strictly
smaller real grading. -/
theorem compactLeviQuotientExterior_exists_topGradeBasis
    (t : AlgebraicGroupLieAlgebra ℂ B)
    (ht : (K).inclusion t = Q.compactGradingElement) :
    letI := exteriorPowerComodule (c) Q.degree
    let A : Module.End ℂ (⋀[ℂ]^Q.degree W) := coactComponent (tangentFunctional B t)
    ∃ (J : Type u) (b : Basis J ℂ (⋀[ℂ]^Q.degree W)) (d : J → ℂ) (i : J),
      (∀ j, A (b j) = d j • b j) ∧
      d i = Q.compactRadicalTrace hC hB t ∧
      (∀ j, j ≠ i → (d j).re < (Q.compactRadicalTrace hC hB t).re) := by
  obtain ⟨J, b, a, i, h, ht', hstrict, _⟩ :=
    Q.compactLeviQuotientExterior_exists_topGradeBasis_with_radical_tuple hC hB t ht
  exact ⟨J, b, a, i, h, ht', hstrict⟩

set_option maxHeartbeats 1200000 in
/-- The two real bounds for the exterior grading, with strictness
at the upper endpoint outside the induction degree. -/
theorem compactLeviQuotientExterior_grading_bounds (t : AlgebraicGroupLieAlgebra ℂ B)
    (ht : (K).inclusion t = Q.compactGradingElement) (n : ℕ) :
    letI := exteriorPowerComodule (c) n
    let A : Module.End ℂ (⋀[ℂ]^n W) := coactComponent (tangentFunctional B t)
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      (∀ z : ℂ, z.re < -(Q.compactRadicalTrace hC hB t).re → A.eigenspace z = ⊥) ∧
      (∀ z : ℂ, (Q.compactRadicalTrace hC hB t).re < z.re → A.eigenspace z = ⊥) ∧
      (∀ z : ℂ, (Q.compactRadicalTrace hC hB t).re ≤ z.re → n ≠ Q.degree → A.eigenspace z = ⊥) := by
  obtain ⟨hdiag, hlo, hhi, htop, _⟩ := Q.compactLeviQuotientExterior_grading_description hC hB t ht n
  exact ⟨hdiag, hlo, hhi, htop⟩


/-- The real grading on every relative exterior power is bounded below
by the negative compact nilradical trace. -/
theorem compactLeviQuotientExterior_grading_bound (t : AlgebraicGroupLieAlgebra ℂ B)
    (ht : (K).inclusion t = Q.compactGradingElement) (n : ℕ) :
    letI := exteriorPowerComodule (c) n
    let A : Module.End ℂ (⋀[ℂ]^n W) := coactComponent (tangentFunctional B t)
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      ∀ z : ℂ, z.re < -(Q.compactRadicalTrace hC hB t).re → A.eigenspace z = ⊥ := by
  have h := Q.compactLeviQuotientExterior_grading_bounds hC hB t ht n
  exact ⟨h.1, h.2.1⟩

end ClassicalFPP.ProperThetaStableParabolic
