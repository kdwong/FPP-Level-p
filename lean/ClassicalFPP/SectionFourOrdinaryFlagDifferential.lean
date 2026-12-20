import ClassicalFPP.SectionFourOrdinaryFlagGradedBlocks
import ClassicalFPP.SectionFourOrdinarySplitProjectionTrace
import ClassicalFPP.SectionFourOrdinaryCompactChangeOfBasis

/-! Infinitesimal comparison of the actual flag determinant with
the corresponding scalar coordinate of the ordinary split projection. -/

noncomputable section

open Matrix LieAlgebra TauCeti.GeneralLinear Langlands.ClassicalAndExceptionalGroups
  Langlands.RealCoveringGroups
open scoped TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
  (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "C" => centralRealCartanChange s hs

private local instance : IsKilling ℝ spR := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

/-- For each prescribed inducing factor the logarithmic determinant
differential equals its dimension times its actual split coordinate. -/
theorem centralOrdinaryFlagLogAbsDet_splitProjection
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (q : Fin (n - s)) (f : ℝ → centralRealSplitFlagParabolic hs x.val)
    (Y : spR) (h₀ : f 0 = 1)
    (hY : HasDerivAt (fun t ↦ ((C)⁻¹).val * (f t).val.val * (C).val)
      (((C)⁻¹).val * Y.val * (C).val) 0) :
    HasDerivAt (fun t ↦ (centralFlagGradeLogAbsDet hs x.val
      (x.val (centralSplitAxisRepresentative s q)) (f t)).toAdd)
      ((Fintype.card {i : Fin n // centralSplitAxis s hs i = q} : ℝ) *
        (centralSignSplitProjection hs hpos mu hmu hlen hform q
          (J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] Y))).re) 0 := by
  let a := x.val (centralSplitAxisRepresentative s q)
  let M := ((C)⁻¹).val * Y.val * (C).val
  let e := centralOrdinaryFlagGradeEquiv hs hpos mu hmu hlen hform J x hx q
  have hm : (centralRealSplitCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] Y)).val = M.map Complex.ofRealHom := by
    rw [centralRealSplitCoordinates_matrix, symplecticComplexification_tmul, one_smul]
    change ((C)⁻¹).val.map Complex.ofRealHom * Y.val.map Complex.ofRealHom *
      (C).val.map Complex.ofRealHom = (((C)⁻¹).val * Y.val * (C).val).map Complex.ofRealHom
    rw [Matrix.map_mul, Matrix.map_mul]
  have ht := centralOrdinarySplitProjection_mul_dim_eq_trace hs hpos mu hmu hlen hform J q Y
  rw [hm] at ht
  have hr := congrArg Complex.re ht
  have hmEntry (i j : Fin n ⊕ Fin n) :
      (M.map Complex.ofRealHom) i j = (M i j : ℂ) := rfl
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, hmEntry, Complex.ofReal_re] at hr
  have he := e.sum_comp (fun i : OrdinaryFlagGrade x.val a ↦ M i.val i.val)
  change (∑ i : {i : Fin n // centralSplitAxis s hs i = q}, M (.inl i.val) (.inl i.val)) =
    ∑ i : OrdinaryFlagGrade x.val a, M i.val i.val at he
  rw [hr, he]
  exact centralFlagGradeLogAbsDet_hasDerivAt_curve hs x.val a f M h₀ hY

/-- The compact intersection of the chosen flag parabolic is the
compact centralizer of the regular split diagonal in the mixed frame. -/
theorem centralOrdinaryFlag_compact_iff_regular
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (k : symplecticOrthogonalSubgroup (Fin n)) :
    k.val ∈ centralRealSplitFlagParabolic hs x.val ↔
      Commute (((C)⁻¹).val * k.val.val * (C).val)
        (Matrix.diagonal (centralRegularSplitWeights s hs)) := by
  rw [centralRealSplitFlagParabolic_compact_iff]
  let X := ((C)⁻¹).val * k.val.val * (C).val
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val
  let d := centralRegularSplitWeights s hs
  have hsupp (v : Fin n ⊕ Fin n → ℝ) :
      Commute X (Matrix.diagonal v) ↔ ∀ i j, v i ≠ v j → X i j = 0 := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      commute_realDiagonal_iff_support v X
  change Commute X (Matrix.diagonal w) ↔ Commute X (Matrix.diagonal d)
  rw [hsupp w, hsupp d]
  have he (i j : Fin n ⊕ Fin n) : w i = w j ↔ d i = d j :=
    (centralOrdinaryGrading_signed_eq_iff hs hpos mu hmu hlen hform J x hx i j).trans
      (centralRegularSplitWeights_eq_iff_sameBlock s hs i j).symm
  exact ⟨fun h i j hij ↦ h i j (fun heq ↦ hij ((he i j).mp heq)),
    fun h i j hij ↦ h i j (fun heq ↦ hij ((he i j).mpr heq))⟩

/-- The compact intersection consists precisely of the real points of
the original ordinary compact inducing subgroup in its defining matrices. -/
theorem centralOrdinaryFlag_compact_iff_realPoint
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (x : centralSplitFunctions s hs)
    (hx : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)
    (k : symplecticOrthogonalSubgroup (Fin n)) :
    k.val ∈ centralRealSplitFlagParabolic hs x.val ↔
      ∃ p : centralOriginalOrdinaryCompactCoordinateAlgebra s hs →ₐ[ℝ] ℝ,
        centralOriginalOrdinaryCompactPointMatrix s hs ℝ p = k.val.val := by
  let D := Matrix.diagonal (centralRegularSplitWeights s hs)
  let H := (centralRegularRealSplit s hs).val
  let c := (C).val
  let e := ((C)⁻¹).val
  have hce : c * e = 1 := congrArg Subtype.val (mul_inv_cancel (C))
  have hec : e * c = 1 := congrArg Subtype.val (inv_mul_cancel (C))
  have hH : H = c * D * e := centralRegularRealSplit_eq_conjugate s hs
  let E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →*
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    { toFun := fun M ↦ e * M * c
      map_one' := by rw [Matrix.mul_one, hec]
      map_mul' := fun P Q ↦ by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc c e, hce, Matrix.one_mul] }
  have hE : Function.Injective E := by
    intro P Q hpq
    have hh := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ c * M * e) hpq
    change c * (e * P * c) * e = c * (e * Q * c) * e at hh
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc c e, hce, Matrix.one_mul, Matrix.mul_one] using hh
  have hD : E H = D := by
    change e * H * c = D
    rw [hH]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc e c, hec, Matrix.one_mul, Matrix.mul_one]
  have hcomm : k.val ∈ centralRealSplitFlagParabolic hs x.val ↔ Commute k.val.val H := by
    rw [centralOrdinaryFlag_compact_iff_regular hs hpos mu hmu hlen hform J x hx]
    change Commute (E k.val.val) D ↔ _
    rw [← hD]
    exact ⟨Commute.of_map hE, fun h ↦ h.map E⟩
  rw [hcomm]
  constructor
  · intro hk
    have ho := (Matrix.mem_orthogonalGroup_iff' _ _).mp k.property
    have hf : toSymplecticBlocks n ℝ
        ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ ℝ)) = H := by
      rw [centralOriginalOrdinarySplitForm, ← toSymplecticBlocks_map, AlgEquiv.apply_symm_apply]
      rw [Algebra.algebraMap_self]
      exact Matrix.ext fun _ _ ↦ rfl
    have hp := (orthogonal_preserves_form_iff_commute k.val.val H ho).mpr hk
    let p := centralOriginalOrdinaryCompactEval s hs k.val.val k.val.property ho (hf.symm ▸ hp)
    exact ⟨p, centralOriginalOrdinaryCompactEval_matrix s hs _ _ _ _⟩
  · rintro ⟨p, hpMatrix⟩
    rw [← hpMatrix]
    have hp := centralOriginalOrdinaryCompactPointMatrix_commute_split s hs ℝ p
    simpa [H] using hp

end ClassicalFPP.SectionFour
