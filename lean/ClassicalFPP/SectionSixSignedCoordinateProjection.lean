import ClassicalFPP.SectionSixCoordinateProjectionTransfer
import ClassicalFPP.SectionSixRestrictedPositiveRoots

/-! Real signed coordinates for the original positive chamber and its metric. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def signedRealCoordinateBasis {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (s : I → Bool) : Basis (Fin n) ℝ (I → ℝ) :=
  (realCoordinateBasis f).unitsSMul (fun i ↦ if s (f i) then (-1 : ℝˣ) else 1)

theorem signedRealCoordinateBasis_apply {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Fin n ≃ I) (s : I → Bool) (i : Fin n) :
    signedRealCoordinateBasis f s i = if s (f i) then -realCoordinateBasis f i else realCoordinateBasis f i := by
  cases h : s (f i) <;> simp [signedRealCoordinateBasis, Basis.unitsSMul_apply, h, Units.smul_def]

theorem realCoordinateWeightMap_signed_basis {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (e : Basis I ℂ V) (η : V →+ ℝ) {n : ℕ} (f : Fin n ≃ I) (i : Fin n) :
    realCoordinateWeightMap e
      (signedRealCoordinateBasis f (fun p ↦ decide (η (e p) < 0)) i) = nonnegativeHeightBasis e η (f i) := by
  rw [signedRealCoordinateBasis_apply, nonnegativeHeightBasis_apply]
  by_cases h : η (e (f i)) < 0 <;>
    simp [h, realCoordinateBasis_apply, realCoordinateWeightMap_single]

theorem signedRealCoordinateBasis_diagonal {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (B : LinearMap.BilinForm ℝ (I → ℝ)) (f : Fin n ≃ I) (s : I → Bool) (i : Fin n) :
    B (signedRealCoordinateBasis f s i) (signedRealCoordinateBasis f s i) =
      B (realCoordinateBasis f i) (realCoordinateBasis f i) := by
  rw [signedRealCoordinateBasis_apply]
  split_ifs <;> simp

theorem signedRealCoordinateBasis_gram {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (B : LinearMap.BilinForm ℝ (I → ℝ)) (f : Fin n ≃ I) (s : I → Bool) (c : ℝ)
    (hgram : ∀ i j, B (realCoordinateBasis f i) (realCoordinateBasis f j) = if i = j then c else 0) :
    ∀ i j, B (signedRealCoordinateBasis f s i) (signedRealCoordinateBasis f s j) = if i = j then c else 0 := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [signedRealCoordinateBasis_diagonal, hgram, if_pos rfl]
  · rw [signedRealCoordinateBasis_apply, signedRealCoordinateBasis_apply]
    split_ifs <;> simp [hgram, hij]

theorem complexPositiveRowRoots_image_real_basis {I V U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℂ U] [Module ℝ U]
    {n : ℕ} (E : Type*) (r : Basis (Fin n) ℝ V) (e : Basis I ℂ U) (f : Fin n → I)
    (W : V →ₗ[ℝ] U) (hbasis : ∀ i, W (r i) = e (f i)) :
    (((if Nonempty E then orthogonalPositiveShortRoots r else ∅) ∪ orthogonalPositiveLongRoots r).image W) =
      complexPositiveRowRoots E e f := by
  have hs : (orthogonalPositiveShortRoots r).image W = complexPositiveShortRowRoots e f := by
    simp only [orthogonalPositiveShortRoots, complexPositiveShortRowRoots, Finset.image_image]
    congr 1
    funext i
    exact hbasis i
  have hl : (orthogonalPositiveLongRoots r).image W = complexPositiveLongRowRoots e f := by
    simp only [orthogonalPositiveLongRoots, complexPositiveLongRowRoots, Finset.image_image]
    congr 1
    funext p
    cases hb : p.2.2 <;>
      simp [orthogonalPositiveLongRoot, orthogonalRootSign, signedPositivePairRoot, hbasis, hb]
  rw [Finset.image_union, hl]
  by_cases hE : Nonempty E <;> simp [complexPositiveRowRoots, hE, hs]

theorem finset_eq_of_injective_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    (A : V → W) (hinj : Function.Injective A) (s t : Finset V) (he : s.image A = t.image A) : s = t := by
  ext ν
  constructor
  · intro hν
    have hm : A ν ∈ t.image A := he ▸ Finset.mem_image.mpr ⟨ν, hν, rfl⟩
    obtain ⟨ζ, hζ, hζν⟩ := Finset.mem_image.mp hm
    exact hinj hζν ▸ hζ
  · intro hν
    have hm : A ν ∈ s.image A := he.symm ▸ Finset.mem_image.mpr ⟨ν, hν, rfl⟩
    obtain ⟨ζ, hζ, hζν⟩ := Finset.mem_image.mp hm
    exact hinj hζν ▸ hζ

theorem signed_coordinate_positive_roots_of_regular {ι I V : Type*} [Fintype ι]
    [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (E : Type*) (e : Basis I ℂ V) (η : V →+ ℝ) (root : ι → V) (positive : ι → Prop)
    (β : ι → I → ℝ)
    (hroots : Set.range root = compactRowCoordinateRoots E e)
    (hregular : ∀ α, η (root α) ≠ 0) (hpositive : ∀ α, positive α ↔ 0 < η (root α))
    (hβ : ∀ α, realCoordinateWeightMap e (β α) = root α) :
    ∃ f : Fin (Fintype.card I) ≃ I,
      let r := signedRealCoordinateBasis f (fun p ↦ decide (η (e p) < 0))
      positiveCoordinateRoots positive β =
        (if Nonempty E then orthogonalPositiveShortRoots r else ∅) ∪ orthogonalPositiveLongRoots r := by
  let W := realCoordinateWeightMap e
  obtain ⟨f, _, _, _, hf⟩ := ordered_positive_root_image_of_regular E e η root positive hroots hregular hpositive
  refine ⟨f, ?_⟩
  let r := signedRealCoordinateBasis f (fun p ↦ decide (η (e p) < 0))
  have hr := complexPositiveRowRoots_image_real_basis E r (nonnegativeHeightBasis e η) f W
    (realCoordinateWeightMap_signed_basis e η f)
  apply finset_eq_of_injective_image W (realCoordinateWeightMap_injective e)
  have hw : (positiveCoordinateRoots positive β).image W = (Finset.univ.filter positive).image root := by
    simp only [positiveCoordinateRoots, Finset.image_image]
    congr 1
    funext α
    exact hβ α
  exact hw.trans (hf.trans (by simpa only [r, Finset.image_union] using hr.symm))

theorem content_projection_with_restricted_rho
    {p q n ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (s : Fin (n + 1) ≃ Fin p ⊕ Fin q)
    (hs : Antitone (fun i ↦ Sum.elim (site α ε) (site β δ) (s i))) (κ t : ℝ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin (n + 1)) ℝ V) :
    let b := fun i ↦ Sum.elim (site α ε) (site β δ) (s i)
    let c := fun i ↦ content (sites α β ε δ) (κ - t) (b i)
    IsOrthogonalRootProjection e (orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e)
      (e.equivFun.symm (fun i ↦ (b i : ℝ) + t) -
        (orthogonalLongRho e + e.equivFun.symm (fun _ ↦ κ))) (e.equivFun.symm c) := by
  intro b c
  let u := fun i : Fin (n + 1) ↦ (b i : ℝ) - n - (κ - t) + i.val
  obtain ⟨hc, hc0, hP⟩ := content_projection hα hβ (κ - t) s hs
  have hu : e.equivFun.symm (fun i ↦ (b i : ℝ) + t) -
      (orthogonalLongRho e + e.equivFun.symm (fun _ ↦ κ)) = e.equivFun.symm u := by
    apply e.equivFun.injective
    funext i
    simp only [map_sub, map_add, LinearEquiv.apply_symm_apply, Pi.sub_apply, Pi.add_apply,
      orthogonalLongRho_coordinates]
    rw [Nat.cast_sub (by have := i.isLt; omega : i.val + 1 ≤ n + 1)]
    dsimp [u]
    push_cast
    ring
  rw [hu]
  apply orthogonal_rootProjection_B_of_coordinates e u c hc hc0
  intro y hy hy0
  have hm := hP y hy hy0
  have hn : 0 ≤ ∑ i, (y i - c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

section Signature
variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

theorem signature_original_signed_coordinate_positive_roots (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    let I := Fin a ⊕ Fin b
    let E := Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)
    let e := signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
    let η := cartanWeightRealEvaluation D.h C.positiveElement
    ∃ f : Fin (Fintype.card I) ≃ I,
      let r := signedRealCoordinateBasis f (fun p ↦ decide (η (e p) < 0))
      signaturePositiveRootCoordinates P hθ D Q C hD =
        (if Nonempty E then orthogonalPositiveShortRoots r else ∅) ∪ orthogonalPositiveLongRoots r :=
  signed_coordinate_positive_roots_of_regular
    (Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ))
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)
    (cartanWeightRealEvaluation D.h C.positiveElement) C.root Q.C.rootBase.IsPos
    (signatureRestrictedRootCoordinates P hθ D Q C hD)
    (signature_original_restricted_root_range P hθ D Q C hD hε hδ)
    (signature_bottomLayer_compact_positiveElement_regular (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signature_bottomLayer_full_positive_iff (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (signatureRestrictedRootCoordinates_weight P hθ D Q C hD hε hδ)

include C in
theorem signatureCoordinateWeightForm_signed_scalar (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hcase : (ε + δ) % 2 = 1 ∨ 3 ≤ a + b + ε * δ ∨ a + b ≤ 1)
    {n : ℕ} (f : Fin n ≃ Fin a ⊕ Fin b) (s : Fin a ⊕ Fin b → Bool) :
    ∃ c : ℝ, 0 < c ∧ signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD =
      c • orthogonalCoordinateForm (signedRealCoordinateBasis f s) := by
  obtain ⟨c, hc, hgram⟩ := signature_compact_weightForm_scalar_gram P hθ D Q C hD hε hδ hcase
  refine ⟨c, hc, bilinearForm_eq_coordinateForm_of_basis _ _ c ?_⟩
  apply signedRealCoordinateBasis_gram
  intro i j
  rw [signatureCoordinateWeightForm_basis]
  simpa only [f.injective.eq_iff] using hgram (f i) (f j)

include C in
theorem signatureCoordinateWeightForm_signed_rank_two_projection (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (f : Fin 2 ≃ Fin a ⊕ Fin b) (s : Fin a ⊕ Fin b → Bool) (ν target : Fin a ⊕ Fin b → ℝ)
    (hproj : IsOrthogonalRootProjection (signedRealCoordinateBasis f s)
      (orthogonalPositiveLongRoots (signedRealCoordinateBasis f s)) ν target) :
    IsBilinearRootProjection (signatureCoordinateWeightForm (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
      (orthogonalPositiveLongRoots (signedRealCoordinateBasis f s)) ν target := by
  apply rank_two_rootProjection_of_positive_form _
    (signatureCoordinateWeightForm_symmetric (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD)
    (signedRealCoordinateBasis f s) _
    (signatureCoordinateWeightForm_positive (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD) ν target hproj
  rw [signedRealCoordinateBasis_diagonal, signedRealCoordinateBasis_diagonal]
  exact signatureCoordinateWeightForm_diagonal_eq P hθ D Q C hD hε hδ f 1 0

end Signature
end ClassicalFPP.SectionSix
