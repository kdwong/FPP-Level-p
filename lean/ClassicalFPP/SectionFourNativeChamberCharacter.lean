import ClassicalFPP.SectionFourNativeCartanWeylLift
import ClassicalFPP.SectionFourCommonNativeCharacter
import ClassicalFPP.PositiveCartanConjugateCharacter
import Mathlib.Data.Fin.Tuple.Sort

/-! The squared infinitesimal coordinates do not depend on the native chamber. -/

noncomputable section

open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.SectionFour

variable (n : ℕ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "𝔱" => originalNativeFullCartan n
local notation "c" => originalNativeFullCartanCoordinates n
local notation "B" => originalNativeFullWeightBasis n

/-- The native weight coefficient is evaluation on the corresponding diagonal unit. -/
theorem nativeWeight_repr («λ₀» : Module.Dual ℂ 𝔱) (i : Fin n) :
    (B).repr «λ₀» i = «λ₀» ((c).symm (Pi.single i 1)) := by
  let b := (originalNativeCompactCartanBasis n).map (originalNativeCartanEquiv n).toLinearEquiv
  have hc : c (b i) = Pi.single i 1 := by
    funext j
    rw [← originalNativeFullWeightBasis_eval n j]
    change b.dualBasis j (b i) = _
    simp [Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
  change b.dualBasis.repr «λ₀» i = _
  rw [Basis.dualBasis_repr, ← hc, LinearEquiv.symm_apply_apply]

private theorem native_regular_real_coordinates (H : 𝔱)
    (hreg : ∀ α : (𝔱).root, (α.1 H).re ≠ 0) :
    (∀ i, ((c) H i).re ≠ 0) ∧ Function.Injective (fun i ↦ |((c) H i).re|) := by
  let C : PositiveCartan g := ⟨𝔱, H, hreg⟩
  have hne (p q : Fin n ⊕ Fin n) (hpq : p ≠ q) :
      (nativeSignedDiagonal (c H) p).re ≠ (nativeSignedDiagonal (c H) q).re := by
    have hm : signedCoordinateVector (B) p - signedCoordinateVector (B) q ∈
        Set.range C.rootSystem.root := by
      rw [originalNativeFull_rootSystem_range n]
      exact ⟨p, q, hpq, rfl⟩
    obtain ⟨α, hα⟩ := hm
    have hv := DFunLike.congr_fun hα H
    change α.1 H = _ at hv
    have he (u : Fin n ⊕ Fin n) :
        signedCoordinateVector (B) u H = nativeSignedDiagonal (c H) u := by
      cases u <;> simp [signedCoordinateVector, nativeSignedDiagonal, originalNativeFullWeightBasis_eval]
    rw [LinearMap.sub_apply, he p, he q] at hv
    exact sub_ne_zero.mp (by simpa only [hv, Complex.sub_re] using hreg α)
  constructor
  · intro i hz
    apply hne (.inl i) (.inr i) (by simp)
    simp [nativeSignedDiagonal, hz]
  · intro i j h
    by_contra hij
    rcases (abs_eq_abs.mp h) with he | he
    · exact hne (.inl i) (.inl j) (fun h ↦ hij (Sum.inl.inj h)) he
    · exact hne (.inl i) (.inr j) (by simp) (by simpa [nativeSignedDiagonal] using he)

private theorem native_positive_order_root_signs (H J : 𝔱)
    (hH : StrictAnti (fun i ↦ ((c) H i).re) ∧ ∀ i, 0 < ((c) H i).re)
    (hJ : StrictAnti (fun i ↦ ((c) J i).re) ∧ ∀ i, 0 < ((c) J i).re) :
    ∀ α : (𝔱).root, 0 < (α.1 H).re ↔ 0 < (α.1 J).re := by
  intro α
  obtain ⟨p, q, _, hα⟩ := originalNativeFull_root_coordinates n α
  have hlt (i j : Fin n) :
      ((c) H i).re < ((c) H j).re ↔ ((c) J i).re < ((c) J j).re := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact iff_of_false (not_lt_of_gt (hH.1 hij)) (not_lt_of_gt (hJ.1 hij))
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact iff_of_true (hH.1 hji) (hJ.1 hji)
  rw [hα H, hα J, Complex.sub_re, Complex.sub_re, sub_pos, sub_pos]
  cases p with
  | inl i =>
    cases q with
    | inl j => exact hlt j i
    | inr j =>
      simp only [nativeSignedDiagonal, Sum.elim_inr, Sum.elim_inl, Complex.neg_re]
      exact iff_of_true ((neg_neg_of_pos (hH.2 j)).trans (hH.2 i))
        ((neg_neg_of_pos (hJ.2 j)).trans (hJ.2 i))
  | inr i =>
    cases q with
    | inl j =>
      simp only [nativeSignedDiagonal, Sum.elim_inr, Sum.elim_inl, Complex.neg_re]
      exact iff_of_false (not_lt_of_gt ((neg_neg_of_pos (hH.2 i)).trans (hH.2 j)))
        (not_lt_of_gt ((neg_neg_of_pos (hJ.2 i)).trans (hJ.2 j)))
    | inr j => simpa only [nativeSignedDiagonal, Sum.elim_inr, Complex.neg_re, neg_lt_neg_iff] using hlt i j

private theorem character_under_cartan_automorphism {L : Type}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (hreg : ∀ α : a.root, (α.1 H).re ≠ 0)
    (F : L ≃ₗ⁅ℂ⁆ L) (hm : a.map F.toLieHom = a)
    (hZ : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
      envelopingCenterMapOfLieEquiv F z = z) :
    let e := F.ofSubalgebras a a hm
    ∃ hJ : ∀ α : a.root, (α.1 (e H)).re ≠ 0, ∀ lam : Module.Dual ℂ a,
      (PositiveCartan.mk a (e H) hJ).centralCharacter (e.symm.toLinearEquiv.dualMap lam) =
        (PositiveCartan.mk a H hreg).centralCharacter lam := by
  intro e
  obtain ⟨r, hr, _⟩ := exists_rootEquiv_with_weights a a F hm
  have hJ (α : a.root) : (α.1 (e H)).re ≠ 0 := by
    obtain ⟨β, rfl⟩ := r.surjective α
    rw [show (r β).1 (e H) = β.1 H from hr β H]
    exact hreg β
  have hpos (X : positiveRootSubalgebra a H) : F X.val ∈ positiveRootSubalgebra a (e H) :=
    (congrArg (fun S : LieSubalgebra ℂ L ↦ X.val ∈ S)
      (positiveRootSubalgebra_comap_of_complex_lieEquiv F a a hm H)).mp X.property
  refine ⟨hJ, fun lam ↦ ?_⟩
  symm
  refine PositiveCartan.centralCharacter_eq_of_conjugate_shiftedWeight a H (e H) hreg hJ
    F e (fun _ ↦ rfl) hpos hZ lam (e.symm.toLinearEquiv.dualMap lam) ?_
  intro X
  exact congrArg₂ (fun u v : ℂ ↦ u + v) (congrArg lam (e.symm_apply_apply X))
    (PositiveCartan.rho_eval_transport (PositiveCartan.mk a H hreg)
      (PositiveCartan.mk a (e H) hJ) r e rfl hr X)

private theorem native_signedPermutation_squares
    (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) (e : 𝔱 ≃ₗ⁅ℂ⁆ 𝔱)
    (he : ∀ v : Fin n → ℂ, e ((c).symm v) =
      (c).symm (fun i ↦ if b i then -v (σ i) else v (σ i))) (lam : Module.Dual ℂ 𝔱) :
    symplecticCoordinateSquares (B) (e.symm.toLinearEquiv.dualMap lam) =
      symplecticCoordinateSquares (B) lam := by
  let ψ := e.symm.toLinearEquiv.dualMap lam
  have hψ (X : 𝔱) : ψ (e X) = lam X := congrArg lam (e.symm_apply_apply X)
  have hcoord (i : Fin n) :
      (B).repr lam (σ i) = (if b i then (-1 : ℂ) else 1) * (B).repr ψ i := by
    have hunit : (fun j ↦ if b j then -((Pi.single (σ i) 1 : Fin n → ℂ) (σ j))
        else (Pi.single (σ i) 1 : Fin n → ℂ) (σ j)) =
        (if b i then (-1 : ℂ) else 1) • (Pi.single i 1 : Fin n → ℂ) := by
      funext j
      by_cases hj : j = i
      · subst j
        cases hb : b i <;> simp [hb]
      · have hs : σ j ≠ σ i := σ.injective.ne hj
        simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hs]
    rw [nativeWeight_repr, nativeWeight_repr, ← hψ, he, hunit, map_smul, map_smul, smul_eq_mul]
  have hsq (i : Fin n) : (B).repr ψ i ^ 2 = (B).repr lam (σ i) ^ 2 := by
    rw [hcoord]
    cases hi : b i <;> simp
  change Finset.univ.val.map (fun i ↦ (B).repr ψ i ^ 2) =
    Finset.univ.val.map (fun i ↦ (B).repr lam i ^ 2)
  simp_rw [hsq]
  change Multiset.map ((fun k ↦ (B).repr lam k ^ 2) ∘ σ) Finset.univ.val = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

private theorem native_move_to_positive_order (H : 𝔱)
    (hreg : ∀ α : (𝔱).root, (α.1 H).re ≠ 0) :
    ∃ (J : 𝔱) (hJ : ∀ α : (𝔱).root, (α.1 J).re ≠ 0)
      (E : Module.Dual ℂ 𝔱 ≃ₗ[ℂ] Module.Dual ℂ 𝔱),
      (StrictAnti (fun i ↦ ((c) J i).re) ∧ ∀ i, 0 < ((c) J i).re) ∧
      ∀ «λ»,
        (PositiveCartan.mk 𝔱 J hJ).centralCharacter (E «λ») =
          (PositiveCartan.mk 𝔱 H hreg).centralCharacter «λ» ∧
        symplecticCoordinateSquares (B) (E «λ») = symplecticCoordinateSquares (B) «λ» := by
  let x (i : Fin n) := ((c) H i).re
  obtain ⟨hx₀, hx⟩ := native_regular_real_coordinates n H hreg
  let σ := Tuple.sort (fun i ↦ OrderDual.toDual |x i|)
  let b (i : Fin n) : Bool := decide (x (σ i) < 0)
  let f (v : Fin n → ℂ) (i : Fin n) :=
    if b i then -(v (σ i)) else v (σ i)
  obtain ⟨F, hF, hZ⟩ := exists_nativeCartan_signedPermutation n σ b
  have hmap : (𝔱).map F.toLieHom = 𝔱 := by
    apply LieSubalgebra.toSubmodule_injective
    refine Submodule.eq_of_le_of_finrank_eq ?_ (F.toLinearEquiv.finrank_map_eq (𝔱).toSubmodule)
    rintro _ ⟨Y, hY, rfl⟩
    let W : 𝔱 := ⟨Y, hY⟩
    change F W.val ∈ 𝔱
    rw [← congrArg Subtype.val ((c).symm_apply_apply W), hF]
    exact ((c).symm (f (c W))).property
  let e := F.ofSubalgebras 𝔱 𝔱 hmap
  let J := e H
  have he (v : Fin n → ℂ) : e ((c).symm v) = (c).symm (f v) := Subtype.ext (hF v)
  have hJval : c J = f (c H) := by
    have hh := he (c H)
    rw [LinearEquiv.symm_apply_apply] at hh
    exact (congrArg (c) hh).trans ((c).apply_symm_apply _)
  have hJre (i : Fin n) : ((c) J i).re = |x (σ i)| := by
    rw [hJval]
    by_cases hi : x (σ i) < 0
    · simp [f, b, hi, x, abs_of_neg hi]
    · simp [f, b, hi, x, abs_of_nonneg (le_of_not_gt hi)]
  have hord : StrictAnti (fun i ↦ ((c) J i).re) ∧ ∀ i, 0 < ((c) J i).re := by
    simp_rw [hJre]
    have hs : Antitone (fun i ↦ |x (σ i)|) :=
      Tuple.monotone_sort (fun i ↦ OrderDual.toDual |x i|)
    exact ⟨hs.strictAnti_of_injective (hx.comp σ.injective), fun i ↦ abs_pos.mpr (hx₀ (σ i))⟩
  obtain ⟨hJ, hχ⟩ := character_under_cartan_automorphism 𝔱 H hreg F hmap hZ
  exact ⟨J, hJ, e.symm.toLinearEquiv.dualMap, hord,
    fun lam ↦ ⟨hχ lam, native_signedPermutation_squares n σ b e he lam⟩⟩

/-- Two infinitesimal parameters in arbitrary native chambers with the
same central character have the same multiset of squared coordinates. -/
theorem nativeChambers_coordinateSquares_of_character
    (H J : 𝔱) (hH : ∀ α : (𝔱).root, (α.1 H).re ≠ 0)
    (hJ : ∀ α : (𝔱).root, (α.1 J).re ≠ 0) («λ₀» «λ₁» : Module.Dual ℂ 𝔱)
    (h : (PositiveCartan.mk 𝔱 H hH).centralCharacter «λ₀» =
      (PositiveCartan.mk 𝔱 J hJ).centralCharacter «λ₁») :
    symplecticCoordinateSquares (B) «λ₀» = symplecticCoordinateSquares (B) «λ₁» := by
  obtain ⟨H', hH', E, hord, hE⟩ := native_move_to_positive_order n H hH
  obtain ⟨J', hJ', F, jord, hF⟩ := native_move_to_positive_order n J hJ
  obtain ⟨hχ, hsq⟩ := hE «λ₀»
  obtain ⟨jχ, jsq⟩ := hF «λ₁»
  let «λ₀'» := E «λ₀»
  let «λ₁'» := F «λ₁»
  have hsign := native_positive_order_root_signs n H' J' hord jord
  have he : (PositiveCartan.mk 𝔱 H' hH').centralCharacter «λ₀'» =
      (PositiveCartan.mk 𝔱 H' hH').centralCharacter «λ₁'» :=
    hχ.trans (h.trans (jχ.symm.trans
      (PositiveCartan.centralCharacter_eq_of_root_signs 𝔱 H' J' hH' hJ' hsign «λ₁'»).symm))
  obtain ⟨w, hw⟩ := ((PositiveCartan.mk 𝔱 H' hH').centralCharacter_eq_iff «λ₀'» «λ₁'»).mp he
  have hroots : Set.range (PositiveCartan.mk 𝔱 H' hH').rootSystem.root =
      symplecticCoordinateRoots (B) := originalNativeFull_rootSystem_range n
  exact hsq.symm.trans ((congrArg (symplecticCoordinateSquares (B)) hw).trans
    ((symplecticCoordinateSquares_weyl (PositiveCartan.mk 𝔱 H' hH').rootSystem
      (B) hroots w «λ₁'»).trans jsq))

/-- Re-express a character in any prescribed regular native chamber
while retaining the full multiset of squared native coordinates. -/
theorem nativeChambers_exists_parameter
    (H J : 𝔱) (hH : ∀ α : (𝔱).root, (α.1 H).re ≠ 0)
    (hJ : ∀ α : (𝔱).root, (α.1 J).re ≠ 0) («λ» : Module.Dual ℂ 𝔱) :
    ∃ ψ : Module.Dual ℂ 𝔱,
      (PositiveCartan.mk 𝔱 J hJ).centralCharacter ψ =
        (PositiveCartan.mk 𝔱 H hH).centralCharacter «λ» ∧
      symplecticCoordinateSquares (B) ψ = symplecticCoordinateSquares (B) «λ» := by
  obtain ⟨H', hH', E, hord, hE⟩ := native_move_to_positive_order n H hH
  obtain ⟨J', hJ', F, jord, hF⟩ := native_move_to_positive_order n J hJ
  let ψ := F.symm (E «λ»)
  have hFE : F ψ = E «λ» := F.apply_symm_apply _
  have hsign := native_positive_order_root_signs n H' J' hord jord
  obtain ⟨hχ, hsq⟩ := hE «λ»
  obtain ⟨jχ, jsq⟩ := hF ψ
  refine ⟨ψ, ?_, ?_⟩
  · rw [← jχ, hFE, ← hχ]
    exact (PositiveCartan.centralCharacter_eq_of_root_signs 𝔱 H' J' hH' hJ' hsign (E «λ»)).symm
  · rw [← jsq, hFE, hsq]

end ClassicalFPP.SectionFour
