import ClassicalFPP.SectionFourCentralDualFinePair
import ClassicalFPP.SectionFourCentralCartanChangeCentre
import ClassicalFPP.SectionFourOriginalSignedRho

/-! The chamber correction at equal signed sites lies in the actual fine Levi. -/

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

include hμ in
private theorem signedSite_injective : Function.Injective (site μ) :=
  (show StrictAnti (site μ) from by
    intro i j hij
    have hm := hμ (le_of_lt hij)
    have hv : i.val < j.val := hij
    unfold site
    omega).injective

/-- The symmetric partial permutation matrix matching opposite integral sites. -/
def fineTiedSiteMatrix : symmetricMatrices (Fin n) :=
  ⟨fun i j ↦ if site μ i + site μ j = 0 then 1 else 0, by
    classical
    ext i j
    change (if site μ j + site μ i = 0 then (1 : ℂ) else 0) =
      (if site μ i + site μ j = 0 then 1 else 0)
    rw [add_comm (site μ j)]⟩

local notation "B" => (fineTiedSiteMatrix μ).val

private theorem fineTiedSite_content {i j : Fin n} (h : site μ i + site μ j = 0) :
    signedContent μ j = -signedContent μ i := by
  have he : site μ j = -site μ i := by omega
  have hs : Int.sign (site μ j) = -Int.sign (site μ i) := by rw [he, Int.sign_neg]
  have hn : (site μ j).natAbs = (site μ i).natAbs := by rw [he, Int.natAbs_neg]
  simp only [signedContent, hs, hn, Int.cast_neg, neg_mul]

theorem fineTiedSiteMatrix_anticommutes :
    B * diagonal (fun i ↦ (signedContent μ i : ℂ)) =
      -(diagonal (fun i ↦ (signedContent μ i : ℂ)) * B) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.neg_apply, Matrix.diagonal_mul]
  change (if site μ i + site μ j = 0 then (1 : ℂ) else 0) * _ =
    -(_ * (if site μ i + site μ j = 0 then (1 : ℂ) else 0))
  by_cases h : site μ i + site μ j = 0
  · simp [h, fineTiedSite_content μ h]
  · simp [h]

include hμ in
private theorem fineTiedSiteMatrix_square :
    B * B = diagonal (fun i ↦ if ∃ j, site μ i + site μ j = 0 then (1 : ℂ) else 0) := by
  classical
  ext i k
  rw [Matrix.mul_apply]
  by_cases h : ∃ j, site μ i + site μ j = 0
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · change (if site μ i + site μ j = 0 then (1 : ℂ) else 0) *
        (if site μ j + site μ k = 0 then (1 : ℂ) else 0) = _
      by_cases hik : i = k
      · subst k
        have hex : ∃ q, site μ i + site μ q = 0 := ⟨j, hj⟩
        rw [Matrix.diagonal_apply_eq, if_pos hex, if_pos hj, add_comm (site μ j), if_pos hj, one_mul]
      · have hkj : site μ j + site μ k ≠ 0 := by
          intro he
          exact hik (signedSite_injective μ hμ (by omega))
        simp [hj, hkj, hik, Matrix.diagonal_apply]
    · intro q _ hq
      have hn : site μ i + site μ q ≠ 0 := by
        intro he
        exact hq (signedSite_injective μ hμ (by omega))
      change (if site μ i + site μ q = 0 then (1 : ℂ) else 0) * _ = 0
      simp [hn]
    · simp
  · have hn (j : Fin n) : site μ i + site μ j ≠ 0 := fun hj ↦ h ⟨j, hj⟩
    change (∑ j, (if site μ i + site μ j = 0 then (1 : ℂ) else 0) * B j k) = _
    simp [hn, h, Matrix.diagonal_apply]

include hμ in
theorem fineTiedSiteMatrix_cube : B * B * B = B := by
  classical
  rw [fineTiedSiteMatrix_square μ hμ]
  ext i j
  rw [Matrix.diagonal_mul]
  change (if ∃ q, site μ i + site μ q = 0 then (1 : ℂ) else 0) *
    (if site μ i + site μ j = 0 then (1 : ℂ) else 0) = _
  by_cases hij : site μ i + site μ j = 0
  · have he : ∃ q, site μ i + site μ q = 0 := ⟨j, hij⟩
    simp [hij, he, fineTiedSiteMatrix]
  · simp [hij, fineTiedSiteMatrix]

include hμ in
/-- The reflection at the tied sites is inner in the fine Levi, even
when some sites have no opposite partner. -/
theorem fineTiedSite_conjugation :
    let L := originalRotationLeviLie n (signedContent μ)
    let g := ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
    let N := (originalNativeSymplecticMatrixCoordinates n).lie
    let W := Matrix.fromBlocks (1 - B * B) B (-B) (1 - B * B)
    ∃ (W' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (F : g ≃ₗ⁅ℂ⁆ g) (f : L ≃ₗ⁅ℂ⁆ L),
      W * W' = 1 ∧
      (∀ X, (N (F X)).val * W = W * (N X).val) ∧
      (∀ X, fineLeviNativeMatrix (signedContent μ) (f X) * W =
        W * fineLeviNativeMatrix (signedContent μ) X) ∧
      (∀ X : L, (f X).val = F X.val) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
        TauCeti.UniversalEnvelopingAlgebra.map ℂ f.toLieHom z.val = z.val :=
  fineLevi_centreFixed_partial_shears (signedContent μ) (fineTiedSiteMatrix μ)
    (fineTiedSiteMatrix_anticommutes μ) (fineTiedSiteMatrix_cube μ hμ)


/-- An axis is paired if its negative site occurs in the same row. -/
def fineSiteHasPartner (i : Fin n) : Prop := ∃ j, site μ i + site μ j = 0

private def fineSitePartner (i : Fin n) : Fin n := by
  classical
  exact if h : fineSiteHasPartner μ i then h.choose else i

include hμ in
private theorem fineSitePartner_eq {i j : Fin n} (h : site μ i + site μ j = 0) :
    fineSitePartner μ i = j := by
  classical
  have h₀ : fineSiteHasPartner μ i := ⟨j, h⟩
  have h₁ := h₀.choose_spec
  unfold fineSitePartner
  rw [dif_pos h₀]
  apply signedSite_injective μ hμ
  omega

private theorem fineSitePartner_tie {i : Fin n} (h : fineSiteHasPartner μ i) :
    site μ i + site μ (fineSitePartner μ i) = 0 := by
  classical
  simpa only [fineSitePartner, dif_pos h] using h.choose_spec

private theorem fineSitePartner_fixed {i : Fin n} (h : ¬fineSiteHasPartner μ i) :
    fineSitePartner μ i = i := by
  classical
  simp only [fineSitePartner, dif_neg h]

/-- The partner permutation fixes unpaired sites and is an involution. -/
def fineSitePartnerPerm (hμ : Antitone μ) : Equiv.Perm (Fin n) := by
  classical
  refine Function.Involutive.toPerm (fineSitePartner μ) (fun i ↦ ?_)
  by_cases h : fineSiteHasPartner μ i
  · exact fineSitePartner_eq μ hμ (by
      rw [add_comm]
      exact fineSitePartner_tie μ h)
  · rw [fineSitePartner_fixed μ h, fineSitePartner_fixed μ h]

private theorem fineSitePartnerPerm_apply (i : Fin n) :
    fineSitePartnerPerm μ hμ i = fineSitePartner μ i := rfl

/-- The sign of the tied-site correction is negative precisely at
the axes whose opposite site occurs. -/
def fineSiteCorrectionSign (i : Fin n) : Bool := by
  classical
  exact decide (¬ fineSiteHasPartner μ i)

private theorem fineSiteCorrectionSign_iff (i : Fin n) :
    fineSiteCorrectionSign μ i = true ↔ ¬fineSiteHasPartner μ i := by
  classical
  simp only [fineSiteCorrectionSign, decide_eq_true_eq]

theorem fineSiteCorrection_grading (i : Fin n) :
    signedRealCoordinateChange (fineSitePartnerPerm μ hμ) (fineSiteCorrectionSign μ)
      (signedContent μ) i = signedContent μ i := by
  classical
  simp only [signedRealCoordinateChange, fineSiteCorrectionSign_iff, fineSitePartnerPerm_apply]
  by_cases h : fineSiteHasPartner μ i
  · rw [if_neg (not_not.mpr h), fineTiedSite_content μ (fineSitePartner_tie μ h), neg_neg]
  · rw [if_pos h, fineSitePartner_fixed μ h]

private theorem real_site_lt_of_integer_site_lt {a b : ℤ} {x y : ℝ}
    (h : a < b) (hx : x < 1 / 2) (hy : -(1 / 2) < y) :
    (a : ℝ) + x < (b : ℝ) + y := by
  have hab : a + 1 ≤ b := by omega
  have hr : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  linarith

private theorem signedPerturbation_bounds (v : Fin n → ℝ)
    (hv : ∀ i, -(1 / 2 : ℝ) < v i ∧ v i < 1 / 2) (a : Fin n ⊕ Fin n) :
    -(1 / 2 : ℝ) < signedRealDiagonal v a ∧ signedRealDiagonal v a < 1 / 2 := by
  cases a with
  | inl i => exact hv i
  | inr i =>
    exact ⟨neg_lt_neg (hv i).2, (neg_lt_neg (hv i).1).trans_eq (neg_neg _)⟩

/-- The correction sends the chamber defined by a negative
perturbation of the sites to that defined by a positive perturbation.
At equal signed sites the two signed axes are interchanged. -/
theorem fineSiteCorrection_signed_order (v : Fin n → ℝ)
    (hv : ∀ i, 0 < v i ∧ v i < 1 / 2) (p q : Fin n ⊕ Fin n) :
    let d := signedRealCoordinateChange (fineSitePartnerPerm μ hμ) (fineSiteCorrectionSign μ)
      (fun i ↦ (site μ i : ℝ) - v i)
    signedRealDiagonal d p < signedRealDiagonal d q ↔
      signedRealDiagonal (originalLowestPositiveVector μ) p <
        signedRealDiagonal (originalLowestPositiveVector μ) q := by
  classical
  intro d
  let t (i : Fin n) := if fineSiteHasPartner μ i then v (fineSitePartner μ i) else -v i
  have hd (i : Fin n) : d i = (site μ i : ℝ) + t i := by
    simp only [d, t, signedRealCoordinateChange, fineSiteCorrectionSign_iff, fineSitePartnerPerm_apply]
    by_cases h : fineSiteHasPartner μ i
    · have hw : site μ (fineSitePartner μ i) = -site μ i := by
        have := fineSitePartner_tie μ h
        omega
      rw [if_neg (not_not.mpr h), if_pos h, hw, Int.cast_neg]
      ring
    · rw [if_pos h, if_neg h, fineSitePartner_fixed μ h, sub_eq_add_neg]
  have ht (i : Fin n) : -(1 / 2 : ℝ) < t i ∧ t i < 1 / 2 := by
    by_cases h : fineSiteHasPartner μ i
    · simp only [t, if_pos h]
      have := hv (fineSitePartner μ i)
      constructor <;> linarith
    · simp only [t, if_neg h]
      have := hv i
      constructor <;> linarith
  let S : Fin n ⊕ Fin n → ℤ := Sum.elim (site μ) (fun i ↦ -site μ i)
  let P₁ := signedRealDiagonal t
  let P₂ := signedRealDiagonal (originalLowestPerturbation n)
  have h₁ (a : Fin n ⊕ Fin n) : signedRealDiagonal d a = (S a : ℝ) + P₁ a := by
    cases a <;> simp [S, P₁, signedRealDiagonal, hd] <;> ring
  have h₂ (a : Fin n ⊕ Fin n) : signedRealDiagonal (originalLowestPositiveVector μ) a =
      (S a : ℝ) + P₂ a := by
    cases a <;> simp [S, P₂, signedRealDiagonal, originalLowestPositiveVector] <;> ring
  have hB₁ := signedPerturbation_bounds t ht
  have hB₂ := signedPerturbation_bounds (originalLowestPerturbation n) (fun i ↦
    ⟨lt_trans (by norm_num) (originalLowestPerturbation_bounds n i).1,
      (originalLowestPerturbation_bounds n i).2⟩)
  rcases lt_trichotomy (S p) (S q) with h | h | h
  · rw [h₁, h₁, h₂, h₂]
    exact iff_of_true (real_site_lt_of_integer_site_lt h (hB₁ p).2 (hB₁ q).1)
      (real_site_lt_of_integer_site_lt h (hB₂ p).2 (hB₂ q).1)
  · rw [h₁, h₁, h₂, h₂, h, add_lt_add_iff_left, add_lt_add_iff_left]
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        have hij := signedSite_injective μ hμ (show site μ i = site μ j from h)
        subst j
        simp only [lt_self_iff_false]
      | inr j =>
        have hij : site μ i + site μ j = 0 := by
          have hh : site μ i = -site μ j := h
          omega
        have hi : fineSiteHasPartner μ i := ⟨j, hij⟩
        have hj : fineSiteHasPartner μ j := ⟨i, by omega⟩
        change t i < -t j ↔ originalLowestPerturbation n i < -originalLowestPerturbation n j
        have hti : 0 < t i := by simpa only [t, if_pos hi] using (hv (fineSitePartner μ i)).1
        have htj : 0 < t j := by simpa only [t, if_pos hj] using (hv (fineSitePartner μ j)).1
        have ha := (originalLowestPerturbation_bounds n i).1
        have hb := (originalLowestPerturbation_bounds n j).1
        exact iff_of_false (not_lt_of_gt ((neg_lt_zero.mpr htj).trans hti))
          (not_lt_of_gt ((neg_lt_zero.mpr hb).trans ha))
    | inr i =>
      cases q with
      | inl j =>
        have hij : site μ i + site μ j = 0 := by
          have hh : -site μ i = site μ j := h
          omega
        have hi : fineSiteHasPartner μ i := ⟨j, hij⟩
        have hj : fineSiteHasPartner μ j := ⟨i, by omega⟩
        change -t i < t j ↔ -originalLowestPerturbation n i < originalLowestPerturbation n j
        have hti : 0 < t i := by simpa only [t, if_pos hi] using (hv (fineSitePartner μ i)).1
        have htj : 0 < t j := by simpa only [t, if_pos hj] using (hv (fineSitePartner μ j)).1
        have ha := (originalLowestPerturbation_bounds n i).1
        have hb := (originalLowestPerturbation_bounds n j).1
        exact iff_of_true ((neg_lt_zero.mpr hti).trans htj) ((neg_lt_zero.mpr ha).trans hb)
      | inr j =>
        have hij := signedSite_injective μ hμ (neg_injective (show -site μ i = -site μ j from h))
        subst j
        simp only [lt_self_iff_false]
  · rw [h₁, h₁, h₂, h₂]
    exact iff_of_false (not_lt_of_gt (real_site_lt_of_integer_site_lt h (hB₁ q).2 (hB₁ p).1))
      (not_lt_of_gt (real_site_lt_of_integer_site_lt h (hB₂ q).2 (hB₂ p).1))

set_option maxRecDepth 4096 in
/-- On the reflected Cartan the tied-site correction takes the
transported positive element to the prescribed positive chamber. -/
theorem fineSiteCorrection_dual_positive_roots (α : (originalNativeFullCartan n).root) :
    let ν := dualWeight μ
    let e := originalSignedCartanEquiv n (fineSitePartnerPerm ν (dualWeight_antitone μ hμ))
      (fineSiteCorrectionSign ν)
    let H := originalNativeFullCartanParameter n (fun i ↦ -originalLowestPositiveVector μ i.rev)
    0 < (α.1 (e H)).re ↔
      0 < (α.1 ((originalLowestPositiveCartan n ν (dualWeight_antitone μ hμ)).positiveElement)).re := by
  intro ν e H
  obtain ⟨p, q, _, he⟩ := originalNativeFull_root_real_coordinates n α
  let v := fun i : Fin n ↦ originalLowestPerturbation n i.rev
  have hx : (fun i : Fin n ↦ -originalLowestPositiveVector μ i.rev) =
      fun i ↦ (site ν i : ℝ) - v i := by
    funext i
    simp only [ν, v, originalLowestPositiveVector, dualWeight_site, Int.cast_neg, sub_eq_add_neg, neg_add]
  dsimp only [e, H, originalLowestPositiveCartan, originalNativeFullPositiveCartan]
  rw [originalSignedCartanEquiv_parameter, hx, he, he, sub_pos, sub_pos]
  exact fineSiteCorrection_signed_order ν (dualWeight_antitone μ hμ)
    v (fun i ↦ originalLowestPerturbation_bounds n i.rev) q p


/-- At a tied site the matrix conjugation has exactly the stated signed
permutation on the native Cartan. -/
theorem fineTiedSite_matrix_cartan (v : Fin n → ℂ) :
    let W := Matrix.fromBlocks (1 - B * B) B (-B) (1 - B * B)
    let z := signedCoordinateChange (fineSitePartnerPerm μ hμ) (fineSiteCorrectionSign μ) v
    (symplecticLevi (Matrix.diagonal z)).val * W =
      W * (symplecticLevi (Matrix.diagonal v)).val := by
  classical
  intro W z
  let d := Matrix.diagonal v
  let d' := Matrix.diagonal z
  let P := 1 - B * B
  have hP : P = Matrix.diagonal (fun i ↦ if fineSiteHasPartner μ i then (0 : ℂ) else 1) := by
    rw [show P = 1 - B * B from rfl, fineTiedSiteMatrix_square μ hμ,
      ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext i
    by_cases hi : ∃ j, site μ i + site μ j = 0
    · rw [if_pos hi, if_pos (show fineSiteHasPartner μ i from hi), sub_self]
    · rw [if_neg hi, if_neg (show ¬fineSiteHasPartner μ i from hi), sub_zero]
  have hdiag : d' * P = P * d := by
    dsimp only [d, d']
    rw [hP, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : fineSiteHasPartner μ i
    · simp [hi]
    · simp [hi, z, signedCoordinateChange, fineSiteCorrectionSign_iff, fineSitePartnerPerm_apply,
        fineSitePartner_fixed μ hi]
  have hoff : d' * B = -(B * d) := by
    ext i j
    dsimp only [d, d']
    rw [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal]
    have hentry : B i j = if site μ i + site μ j = 0 then (1 : ℂ) else 0 := rfl
    rw [hentry]
    by_cases hij : site μ i + site μ j = 0
    · have hi : fineSiteHasPartner μ i := ⟨j, hij⟩
      have hp : fineSitePartnerPerm μ hμ i = j := fineSitePartner_eq μ hμ hij
      simp [hij, hi, z, signedCoordinateChange, fineSiteCorrectionSign_iff, hp]
    · simp [hij]
  change (symplecticLeviMatrix d') * Matrix.fromBlocks P B (-B) P =
    Matrix.fromBlocks P B (-B) P * (symplecticLeviMatrix d)
  have ht : d.transpose = d := Matrix.diagonal_transpose v
  have ht' : d'.transpose = d' := Matrix.diagonal_transpose z
  simp only [symplecticLeviMatrix, ht, ht', Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul,
    hdiag, hoff, neg_neg, neg_zero]

theorem fineTiedSite_conjugation_cartan :
    let L := originalRotationLeviLie n (signedContent μ)
    let g := ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
    let e := originalSignedCartanEquiv n (fineSitePartnerPerm μ hμ) (fineSiteCorrectionSign μ)
    ∃ (F : g ≃ₗ⁅ℂ⁆ g) (f : L ≃ₗ⁅ℂ⁆ L),
      (∀ X : L, (f X).val = F X.val) ∧
      (∀ H : originalNativeFullCartan n, F H.val = (e H).val) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
        TauCeti.UniversalEnvelopingAlgebra.map ℂ f.toLieHom z.val = z.val := by
  intro L g e
  obtain ⟨W', F, f, hW, hF, _, hf, hz⟩ := fineTiedSite_conjugation μ hμ
  refine ⟨F, f, hf, fun H ↦ ?_, hz⟩
  let N := (originalNativeSymplecticMatrixCoordinates n).lie
  apply N.injective
  apply Subtype.ext
  have h := fineTiedSite_matrix_cartan μ hμ (originalNativeFullCartanCoordinates n H)
  have hN (X : originalNativeFullCartan n) :
      (N X.val).val = (symplecticLevi (Matrix.diagonal (originalNativeFullCartanCoordinates n X))).val := by
    exact (originalNativeFullCartan_matrix n X).trans (symplecticLevi_diagonal_matrix _).symm
  have hcoord : originalNativeFullCartanCoordinates n (e H) =
      signedCoordinateChange (fineSitePartnerPerm μ hμ) (fineSiteCorrectionSign μ)
        (originalNativeFullCartanCoordinates n H) :=
    originalSignedCartanEquiv_coordinates n (fineSitePartnerPerm μ hμ) (fineSiteCorrectionSign μ) H
  dsimp only at h
  rw [← hN H, ← hcoord, ← hN (e H)] at h
  have he := (hF H.val).trans h.symm
  have he' := congrArg (fun M ↦ M * W') he
  simp only [mul_assoc, hW, mul_one] at he'
  exact he'

theorem centralDualOrdered_cartan (H : originalNativeFullCartan n) :
    centralDualOrderedLie n H.val =
      ((originalSignedCartanEquiv n Fin.revPerm (fun _ ↦ false)) H).val := by
  let C := originalNativeFullCartanCoordinates n
  let v := C H
  let Hr := originalNativeFullCartanParameter n (fun i ↦ (v i).re)
  let Hi := originalNativeFullCartanParameter n (fun i ↦ (v i).im)
  have he : H = Hr + Complex.I • Hi := by
    apply C.injective
    rw [map_add, map_smul]
    funext i
    change v i = C Hr i + Complex.I * C Hi i
    change v i = C (originalNativeFullCartanParameter n (fun i ↦ (v i).re)) i +
      Complex.I * C (originalNativeFullCartanParameter n (fun i ↦ (v i).im)) i
    rw [originalNativeFullCartanCoordinates_parameter, originalNativeFullCartanCoordinates_parameter,
      mul_comm Complex.I, Complex.re_add_im]
  have hpar (b : Fin n → ℝ) : centralDualOrderedLie n
        (originalNativeFullCartanParameter n b).val =
      (originalSignedCartanEquiv n Fin.revPerm (fun _ ↦ false)
        (originalNativeFullCartanParameter n b)).val := by
    rw [originalSignedCartanEquiv_parameter]
    exact centralDualOrderedLie_parameter n b
  rw [he]
  change _ =
    (originalSignedCartanEquiv n Fin.revPerm (fun _ ↦ false) (Hr + Complex.I • Hi)).val
  rw [map_add, map_smul]
  change centralDualOrderedLie n (Hr.val + Complex.I • Hi.val) =
    (originalSignedCartanEquiv n Fin.revPerm (fun _ ↦ false) Hr).val +
      Complex.I • (originalSignedCartanEquiv n Fin.revPerm (fun _ ↦ false) Hi).val
  rw [map_add, map_smul, hpar, hpar]

end ClassicalFPP.SectionFour
