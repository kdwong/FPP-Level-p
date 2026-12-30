import ClassicalFPP.SectionFourZeroPrincipalStages
import ClassicalFPP.SectionFourZeroSignFlagInduction
import ClassicalFPP.SectionFourSplitFlagCrossings
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCartan
import TauCeti.Algebra.Lie.Sl2.Basic

/-! Root vectors, coroots and normalized evaluation for the minimal signed flag. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- If a parabolic element projects to zero in the inducing Levi, its
action after evaluation is scalar, with the normalized differential. -/
private theorem normalizedEvaluation_kernel
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (Y : N.parabolicData.parabolic) (y : g) (hy : y = Y.val)
    (hY : N.parabolicData.projection Y = 0) (t : ℂ)
    (ht : N.halfDensity.differential Y + χ.differential Y = t) :
    let X := ((N.parameterFunctor χ hP).obj Z)
    let ε := N.parameterEvaluation hP χ Z
    ε.comp (X.action y) = t • ε := by
  subst y
  intro X ε
  apply LinearMap.ext
  intro x
  have h := N.parameterEvaluation_action hP χ Z Y x
  rw [hY, map_zero, LinearMap.zero_apply, zero_add, ht] at h
  exact h

variable {n : ℕ} (a c : Fin n → ℝ)

local notation "P" => originalSymplecticCartanPair n
local notation "B" => ZeroSignCoordinateAlgebra n
local notation "T" => zeroSignCartanPair n
local notation "D" => lemma47OriginalSplitParabolicLie n a
local notation "L" => lemma47OriginalSplitLeviLie n c
local notation "Q" => lemma47SplitLeviPair c
local notation "S" => (D).comap (L).incl
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)
variable (ha : Function.Injective (w a))

local notation "M" => zeroSignStageNormalizedData c f hf (D) (zeroSignFlag_stable a)
local notation "J" => (M).parabolicData.parabolicPair
local notation "K" => zeroSignFlagParabolicPair a

/-- The split parabolic inside the wall Levi embeds into the original
minimal flag, with its restricted sign coaction. -/
def zeroSignFlagStageInclusion : S →ₗ⁅ℂ⁆ D :=
  { toLinearMap := ((L).incl.comp (S).incl).toLinearMap.codRestrict _ Subtype.property
    map_lie' := fun {X Y} ↦ Subtype.ext (((L).incl.comp (S).incl).map_lie X Y) }

private theorem zeroSignFlagStageInclusion_adjoint :
    ((zeroSignFlagStageInclusion a c).toLinearMap.rTensor B).comp (J).adjoint.coact =
      (K).adjoint.coact.comp (zeroSignFlagStageInclusion a c).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply (Module.Flat.rTensor_preserves_injective_linearMap («M» := B) (D).incl.toLinearMap
    Subtype.val_injective)
  change (D).incl.toLinearMap.rTensor B ((zeroSignFlagStageInclusion a c).toLinearMap.rTensor B
    ((J).adjoint.coact x)) = _
  rw [← LinearMap.rTensor_comp_apply]
  change ((L).incl.toLinearMap.comp (S).incl.toLinearMap).rTensor B ((J).adjoint.coact x) = _
  rw [LinearMap.rTensor_comp_apply]
  have hS := LinearMap.congr_fun (zeroSignStageParabolic_adjoint c f hf (D) (zeroSignFlag_stable a)) x
  have hL := LinearMap.congr_fun (zeroPrincipalStageAmbient_adjoint c f hf) x.val
  have hD := LinearMap.congr_fun (zeroSignFlagParabolic_adjoint a) (zeroSignFlagStageInclusion a c x)
  exact (congrArg ((L).incl.toLinearMap.rTensor B) hS).trans (hL.trans hD.symm)

/-- The wall-Levi induction carries the given continuous parameter on
its split diagonal, retaining the original sign coefficient. -/
def zeroSignFlagStageInnerCharacter (ν : Module.Dual ℂ (Fin n → ℂ)) : PairCharacter (J) :=
  (zeroSignFlagParameter a ha ν).pullbackAlong (zeroSignFlagStageInclusion a c)
    (by ext t; rw [zeroSign_tangent_eq_zero t]; simp)
    (zeroSignFlagStageInclusion_adjoint a c f hf)

/-- The inner character on the wall parabolic is the given parameter
applied to the first-half diagonal. In particular its coroot evaluation
contains no contribution from the outer half-density. -/
theorem zeroSignFlagStageInnerCharacter_differential (ν : Module.Dual ℂ (Fin n → ℂ)) (H : S) :
    (zeroSignFlagStageInnerCharacter a c f hf ha ν).differential H =
      ν (zeroSignFlagDiagonal a ha (zeroSignFlagStageInclusion a c H)) := rfl

private theorem zeroSignFlagStageInner_halfDensity_of_split
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (i : U →ₗ[ℂ] S) (p : S →ₗ[ℂ] ℂ) (s : ℂ →ₗ[ℂ] S)
    (hi : Function.Injective i) (hex : LinearMap.range i = p.ker) (hs : p.comp s = LinearMap.id)
    (H : S) (hdiag : (LieAlgebra.ad ℂ S H).comp i = 0)
    (d : ℂ) (hroot : p.comp (LieAlgebra.ad ℂ S H) = d • p) :
    (M).halfDensity.differential H = 1 / 2 * d := by
  rw [(M).halfTrace_eq_adjoint_of_projection_zero rfl]
  change (1 / 2 : ℂ) * LinearMap.trace ℂ S (LieAlgebra.ad ℂ S H) = _
  have h := trace_of_split_exact i p s hi hex hs (LieAlgebra.ad ℂ S H) 0
    (d • LinearMap.id)
    (by simpa only [LinearMap.comp_zero] using hdiag)
    (by
      apply LinearMap.ext
      intro z
      exact LinearMap.congr_fun hroot z)
  simp only [h, map_zero, zero_add, map_smul, LinearMap.trace_id, Module.finrank_self,
    Nat.cast_one, smul_eq_mul, mul_one]

/-- If the inner parabolic consists of a diagonal subalgebra and one
root line, its half-density on the coroot is one. The maps `i`, `p`,
and `s` are the diagonal inclusion, the root coordinate, and the
section given by the root vector. -/
theorem zeroSignFlagStageInner_halfDensity_eq_one
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (i : U →ₗ[ℂ] S) (p : S →ₗ[ℂ] ℂ) (s : ℂ →ₗ[ℂ] S)
    (hi : Function.Injective i) (hex : LinearMap.range i = p.ker) (hs : p.comp s = LinearMap.id)
    (H : S) (hdiag : (LieAlgebra.ad ℂ S H).comp i = 0)
    (hroot : p.comp (LieAlgebra.ad ℂ S H) = (2 : ℂ) • p) :
    (M).halfDensity.differential H = 1 :=
  (zeroSignFlagStageInner_halfDensity_of_split a c f hf i p s hi hex hs H hdiag 2 hroot).trans
    (by norm_num)

/-- The normalized inducing differential on the coroot is the
continuous parameter on that coroot plus one. -/
theorem zeroSignFlagStageInner_normalizedCoroot
    (ν : Module.Dual ℂ (Fin n → ℂ)) (H : S)
    (hρ : (M).halfDensity.differential H = 1) :
    (zeroSignFlagStageInnerCharacter a c f hf ha ν).differential H +
      (M).halfDensity.differential H =
    ν (zeroSignFlagDiagonal a ha (zeroSignFlagStageInclusion a c H)) + 1 := by
  rw [zeroSignFlagStageInnerCharacter_differential, hρ]

include ha in
/-- The possible off-diagonal matrix entries of the inner parabolic
at one wall are those of the positive root vector of the collision. -/
theorem zeroSignFlagStageInner_root_support {p q : Fin n ⊕ Fin n}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Fin n ⊕ Fin n, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (X : S) (i j : Fin n ⊕ Fin n) (hij : i ≠ j)
    (hne : (symplecticComplexification (I := Fin n) X.val.val).val i j ≠ 0) :
    (i = q ∧ j = p) ∨ (i = oppositeSignedSplitAxis p ∧ j = oppositeSignedSplitAxis q) := by
  let matrix := symplecticComplexification (I := Fin n) X.val.val
  have hL : matrix ∈ lemma47SplitLeviMatrixLie («S» := ℂ) c := X.val.property
  have he : w c i = w c j :=
    not_not.mp (fun h ↦ hne ((mem_lemma47SplitLeviMatrixLie c matrix).mp hL i j h))
  have hD : matrix.val.BlockTriangular (fun k ↦ -w a k) := X.property
  have ha' : w a j < w a i := by
    rcases lt_or_gt_of_ne (ha.ne hij) with h | h
    · exact (hne (hD (i := i) (j := j) (neg_lt_neg h))).elim
    · exact h
  rcases signedFlagWall_ordered_collision hpq ha' hc he.symm hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

section WallRoot

attribute [local instance] LieRing.ofAssociativeRing

local notation "Idx" => Fin n ⊕ Fin n
local notation "opp" => oppositeSignedSplitAxis
local notation "e" => symplecticComplexification (I := Fin n)

namespace ZeroSignWallAux

theorem wallRoot_nonzero_weight (b : Fin n → ℝ) {q p i j : Idx}
    (h : symplecticMatrixRootVector q p i j ≠ 0) :
    w b i - w b j = w b q - w b p := by
  have hw : w b = Langlands.signedDiagonalCoordinate b := by
    funext a
    cases a <;> simp [OrdinaryInduction.splitDiagonalWeights, Langlands.signedDiagonalCoordinate]
  rw [hw]
  have he := congrArg (fun X : Matrix Idx Idx ℝ ↦ X i j)
    (lie_symplecticMatrixRootVector b q p)
  simp only [Langlands.diagonal_lie_apply, Matrix.smul_apply, smul_eq_mul] at he
  exact mul_right_cancel₀ h he

def wallRealRootVector (q p : Idx) : LieAlgebra.Symplectic.sp (Fin n) ℝ :=
  ⟨symplecticMatrixRootVector q p, symplecticMatrixRootVector_mem q p⟩

theorem wallRoot_complex_entry (q p i j : Idx) :
    (e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p)).val i j =
      (symplecticMatrixRootVector q p i j : ℂ) := by
  rw [symplecticComplexification_tmul, one_smul]
  rfl

end ZeroSignWallAux

open ZeroSignWallAux

/-- Both standard root matrices of the collision belong to the wall Levi. -/
def zeroSignFlagWallLeviRoot {p q : Idx} (hc : w c p = w c q) : L := by
  let Y := (1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p
  refine ⟨Y, (mem_lemma47SplitLeviMatrixLie c (e Y)).mpr ?_⟩
  intro i j hij
  rw [show (e Y).val i j = _ from wallRoot_complex_entry q p i j]
  by_contra hn
  have h := wallRoot_nonzero_weight c (show symplecticMatrixRootVector q p i j ≠ 0 by
    intro h; exact hn (by simp [h]))
  apply hij
  linarith

/-- The incoming root matrix belongs to the inner parabolic. -/
def zeroSignFlagStageRootVector {p q : Idx} (hpq : w a p < w a q)
    (hc : w c p = w c q) : S := by
  refine ⟨zeroSignFlagWallLeviRoot c hc, ?_⟩
  change (e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p)).val.BlockTriangular (fun i ↦ -w a i)
  intro i j hij
  rw [wallRoot_complex_entry]
  by_contra hn
  have h := wallRoot_nonzero_weight a (show symplecticMatrixRootVector q p i j ≠ 0 by
    intro h; exact hn (by simp [h]))
  linarith

private theorem wallLeviRoot_double_bracket {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) :
    let E := zeroSignFlagWallLeviRoot c hc
    let F := zeroSignFlagWallLeviRoot c hc.symm
    ⁅⁅E, F⁆, E⁆ = (2 : ℂ) • E := by
  intro E F
  have h : ⁅⁅wallRealRootVector q p, wallRealRootVector p q⁆, wallRealRootVector q p⁆ =
      (2 : ℝ) • wallRealRootVector q p := by
    apply Subtype.ext
    exact lie_lie_symplecticMatrixRootVector q p hne.symm
  apply Subtype.ext
  change ⁅⁅(1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p, (1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector p q⁆,
    (1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p⁆ = (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p)
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, h, two_smul, TensorProduct.tmul_add]

/-- The standard rank-one Lie algebra maps to the actual wall Levi.
The standard upper and lower matrix units map to the two collision roots. -/
def zeroSignFlagWallRankOneLieHom {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ L :=
  let E := zeroSignFlagWallLeviRoot c hc
  let F := zeroSignFlagWallLeviRoot c hc.symm
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis ℂ)
    (TauCeti.lie_slFinTwoBasis_zero_one ℂ)
    (TauCeti.lie_slFinTwoBasis_two_zero ℂ)
    (TauCeti.lie_slFinTwoBasis_two_one ℂ)
    E F ⁅E, F⁆ rfl (wallLeviRoot_double_bracket c hc hne)
    (by
      have h := wallLeviRoot_double_bracket c hc.symm hne.symm
      change ⁅⁅F, E⁆, F⁆ = (2 : ℂ) • F at h
      change ⁅⁅E, F⁆, F⁆ = -((2 : ℂ) • F)
      rw [← lie_skew E F, neg_lie, h])

theorem zeroSignFlagWallRankOneLieHom_basis {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q)
    (i : Fin 3) :
    let E := zeroSignFlagWallLeviRoot c hc
    let F := zeroSignFlagWallLeviRoot c hc.symm
    zeroSignFlagWallRankOneLieHom c hc hne (TauCeti.slFinTwoBasis ℂ i) = ![E, F, ⁅E, F⁆] i := by
  simp only [zeroSignFlagWallRankOneLieHom, TauCeti.lieHomOfSl2Basis_apply]

/-- The compact generator of the wall rank-one algebra is the
differential of the compact stabilizer of the same wall. -/
theorem zeroSignFlagWallRankOne_compactTangent {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) :
    let b := TauCeti.slFinTwoBasis ℂ
    let rankOne := zeroSignFlagWallRankOneLieHom c hc hne
    rankOne ((-Complex.I) • (b 0 - b 1)) ∈ (Q).inclusion.range := by
  intro b rankOne
  let U := rankOne ((-Complex.I) • (b 0 - b 1))
  have hU : U = (-Complex.I) • (zeroSignFlagWallLeviRoot c hc - zeroSignFlagWallLeviRoot c hc.symm) := by
    change rankOne ((-Complex.I) • (b 0 - b 1)) = _
    rw [map_smul, map_sub, zeroSignFlagWallRankOneLieHom_basis, zeroSignFlagWallRankOneLieHom_basis]
    rfl
  have hskew : (e U.val).val.transpose = -(e U.val).val := by
    have hentry (i j : Idx) :
        (e U.val).val i j =
          (-Complex.I) * ((symplecticMatrixRootVector q p i j : ℂ) -
            (symplecticMatrixRootVector p q i j : ℂ)) := by
      rw [hU]
      change (e ((-Complex.I) • (((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p) -
        ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector p q)))).val i j = _
      rw [map_smul, map_sub]
      change (-Complex.I) * ((e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p)).val i j -
        (e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector p q)).val i j) = _
      rw [wallRoot_complex_entry, wallRoot_complex_entry]
    have ht (i j : Idx) : symplecticMatrixRootVector q p j i = symplecticMatrixRootVector p q i j :=
      congrArg (fun matrix : Matrix Idx Idx ℝ ↦ matrix i j) (symplecticMatrixRootVector_transpose q p)
    ext i j
    change (e U.val).val j i = -(e U.val).val i j
    rw [hentry, hentry, ht i j, ← ht j i]
    ring
  have hk : U.val ∈ (P).inclusion.range := by
    rw [(P).range_eq_fixed, complexified_fixed_iff (P).theta (P).isCartan.1]
    apply (e).injective
    apply Subtype.ext
    exact (symplecticComplexification_theta (P).theta (fun _ ↦ rfl) U.val).trans
      ((congrArg Neg.neg hskew).trans (neg_neg _))
  have hspan : U.val ∈ (lemma47SplitAmbientPair c).inclusion.range := by
    rw [lemma47SplitCompactTangent_range]
    exact ⟨hk, lemma47OriginalSplitLevi_le_parabolic n c U.property⟩
  obtain ⟨tangent, hD⟩ := hspan
  exact ⟨tangent, Subtype.ext hD⟩

/-- The collision entry is the root coordinate in the inner parabolic. -/
def zeroSignFlagStageRootCoordinate (p q : Idx) : S →ₗ[ℂ] ℂ where
  toFun X := (e X.val.val).val q p
  map_add' X Y := by change (e (X.val.val + Y.val.val)).val q p = _; rw [map_add]; rfl
  map_smul' z X := by change (e (z • X.val.val)).val q p = _; rw [map_smul]; rfl

namespace ZeroSignWallAux

theorem zeroSignFlagStageRootCoordinate_root {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q) :
    zeroSignFlagStageRootCoordinate a c p q (zeroSignFlagStageRootVector a c hpq hc) = 1 := by
  change (e ((1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p)).val q p = 1
  rw [wallRoot_complex_entry, symplecticMatrixRootVector_apply, Complex.ofReal_one]

theorem wallRoot_partner_zero (X : LieAlgebra.Symplectic.sp (Fin n) ℂ)
    (i j : Idx) (h : X.val i j = 0) : X.val (opp j) (opp i) = 0 := by
  have hd := symplectic_diagonal_blocks X
  have hs := symplectic_offDiagonal_blocks_symmetric X
  rcases i with i | i <;> rcases j with j | j
  · have he := congrArg (fun matrix : Matrix (Fin n) (Fin n) ℂ ↦ matrix j i) hd
    change X.val (.inr j) (.inr i) = -X.val (.inl i) (.inl j) at he
    simpa only [oppositeSignedSplitAxis, h, neg_zero] using he
  · exact (hs.1.apply i j).trans h
  · exact (hs.2.apply i j).trans h
  · have he := congrArg (fun matrix : Matrix (Fin n) (Fin n) ℂ ↦ matrix i j) hd
    change X.val (.inr i) (.inr j) = -X.val (.inl j) (.inl i) at he
    exact neg_eq_zero.mp (he.symm.trans h)

end ZeroSignWallAux

include ha in
/-- For the actual inner parabolic, the kernel of the collision entry
is exactly the diagonal subalgebra. -/
theorem zeroSignFlagStageRootCoordinate_eq_zero_iff {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (X : S) :
    zeroSignFlagStageRootCoordinate a c p q X = 0 ↔ (e X.val.val).val.IsDiag := by
  constructor
  · intro hx i j hij
    by_contra hn
    rcases zeroSignFlagStageInner_root_support a c ha hpq hc hs X i j hij hn with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn hx
    · exact hn (wallRoot_partner_zero (e X.val.val) q p hx)
  · intro hx
    exact hx (fun he ↦ (ne_of_lt hpq) (congrArg (w a) he.symm))

include ha in
/-- The actual normalized half-density on any diagonal element of the
inner parabolic is half its weight on the collision entry. -/
theorem zeroSignFlagStageInner_halfDensity_diagonal {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (H : S) (hH : (e H.val.val).val.IsDiag) :
    (M).halfDensity.differential H =
      (1 / 2 : ℂ) * ((e H.val.val).val q q - (e H.val.val).val p p) := by
  let E := zeroSignFlagStageRootVector a c hpq hc
  let b := zeroSignFlagStageRootCoordinate a c p q
  let d := (e H.val.val).val q q - (e H.val.val).val p p
  have hb : b E = 1 := zeroSignFlagStageRootCoordinate_root a c hpq hc
  have hcoord (X : S) : b ⁅H, X⁆ = d * b X := by
    change (e ⁅H.val.val, X.val.val⁆).val q p = d * (e X.val.val).val q p
    rw [LieEquiv.map_lie]
    change ((e H.val.val).val * (e X.val.val).val -
      (e X.val.val).val * (e H.val.val).val) q p = _
    conv_lhs => rw [← hH.diagonal_diag]
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    dsimp only [d, Matrix.diag]
    ring
  have hcomm (X : S) (hX : b X = 0) : ⁅H, X⁆ = 0 := by
    have hD := (zeroSignFlagStageRootCoordinate_eq_zero_iff a c ha hpq hc hs X).mp hX
    apply Subtype.ext
    apply Subtype.ext
    apply (e).injective
    apply Subtype.ext
    change (e ⁅H.val.val, X.val.val⁆).val = (e 0).val
    rw [LieEquiv.map_lie, map_zero]
    change (e H.val.val).val * (e X.val.val).val - (e X.val.val).val * (e H.val.val).val = 0
    rw [← hH.diagonal_diag, ← hD.diagonal_diag, sub_eq_zero]
    exact (Matrix.commute_diagonal _ _).eq
  -- The adjoint action vanishes on the kernel and acts by d on the quotient.
  refine zeroSignFlagStageInner_halfDensity_of_split a c f hf b.ker.subtype b
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight E) Subtype.val_injective
    (Submodule.range_subtype _) ?_ H ?_ d ?_
  · apply LinearMap.ext
    intro z
    change b (z • E) = z
    rw [map_smul, hb, smul_eq_mul, mul_one]
  · apply LinearMap.ext
    intro X
    exact hcomm X.val X.property
  · apply LinearMap.ext
    exact hcoord

private def wallSignedAxisVector : Idx → Fin n → ℝ
  | .inl i => Pi.single i 1
  | .inr i => -Pi.single i 1

namespace ZeroSignWallAux

def wallCorootCoordinates (p q : Idx) : Fin n → ℝ :=
  (if Sum.elim id id p = Sum.elim id id q then (1 / 2 : ℝ) else 1) •
    (wallSignedAxisVector q - wallSignedAxisVector p)

end ZeroSignWallAux

/-- The continuous inducing parameter on the incoming wall coroot. -/
def zeroSignWallCorootParameter (p q : Idx) (ν : Module.Dual ℂ (Fin n → ℂ)) : ℂ :=
  ν (fun i ↦ (wallCorootCoordinates p q i : ℂ))

namespace ZeroSignWallAux

theorem wallCorootCoordinates_weight {p q : Idx} (hne : p ≠ q) :
    w (wallCorootCoordinates p q) q - w (wallCorootCoordinates p q) p = 2 := by
  rcases p with i | i <;> rcases q with j | j <;> by_cases hij : i = j
  all_goals first
    | subst j
      first | exact (hne rfl).elim
            | norm_num [wallCorootCoordinates, wallSignedAxisVector, OrdinaryInduction.splitDiagonalWeights]
    | norm_num [wallCorootCoordinates, wallSignedAxisVector, OrdinaryInduction.splitDiagonalWeights,
        Pi.single_apply, hij, Ne.symm hij]

def wallAxisUpper : Idx → Bool
  | .inl _ => true
  | .inr _ => false

def wallPartnerSign (q p : Idx) : ℝ :=
  if wallAxisUpper q = wallAxisUpper p then -1 else 1

theorem wallRoot_matrix {q p : Idx} (hne : q ≠ p) :
    symplecticMatrixRootVector q p =
      Matrix.single q p 1 +
        if Sum.elim id id q = Sum.elim id id p then 0
        else Matrix.single (opp p) (opp q) (wallPartnerSign q p) := by
  rcases q with i | i <;> rcases p with j | j
  · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
    ext (k | k) (l | l) <;>
      simp [symplecticMatrixRootVector, oppositeSignedSplitAxis, wallPartnerSign, wallAxisUpper,
        Matrix.single_apply, apply_ite (Neg.neg : ℝ → ℝ), and_comm, hij]
  · change Matrix.fromBlocks 0
      (if i = j then Matrix.single i j 1 else Matrix.single i j 1 + Matrix.single j i 1) 0 0 = _
    by_cases hij : i = j <;> ext (k | k) (l | l) <;>
      simp [hij, oppositeSignedSplitAxis, wallPartnerSign, wallAxisUpper, Matrix.single_apply]
  · change Matrix.fromBlocks 0 0
      (if i = j then Matrix.single i j 1 else Matrix.single i j 1 + Matrix.single j i 1) 0 = _
    by_cases hij : i = j <;> ext (k | k) (l | l) <;>
      simp [hij, oppositeSignedSplitAxis, wallPartnerSign, wallAxisUpper, Matrix.single_apply]
  · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inr h)
    ext (k | k) (l | l) <;>
      simp [symplecticMatrixRootVector, oppositeSignedSplitAxis, wallPartnerSign, wallAxisUpper,
        Matrix.single_apply, apply_ite (Neg.neg : ℝ → ℝ), and_comm, hij]

end ZeroSignWallAux

private theorem wallCoroot_diagonal_entry {p q : Idx} (hne : p ≠ q) (k : Idx) :
    w (wallCorootCoordinates p q) k =
      (if q = k then 1 else 0) - (if p = k then 1 else 0) +
        if Sum.elim id id p = Sum.elim id id q then 0
        else (if opp p = k then 1 else 0) - (if opp q = k then 1 else 0) := by
  have haxis (r : Idx) : w (wallSignedAxisVector r) k =
      (if r = k then 1 else 0) - (if opp r = k then 1 else 0) := by
    have flip (i j : Fin n) : i = j ↔ j = i := eq_comm
    cases r <;> cases k <;>
      simp [wallSignedAxisVector, OrdinaryInduction.splitDiagonalWeights, oppositeSignedSplitAxis,
        Pi.single_apply, flip]
  have hw : w (wallCorootCoordinates p q) k =
      (if Sum.elim id id p = Sum.elim id id q then (1 / 2 : ℝ) else 1) *
        (w (wallSignedAxisVector q) k - w (wallSignedAxisVector p) k) := by
    cases k <;> by_cases h : Sum.elim id id p = Sum.elim id id q <;>
      simp [wallCorootCoordinates, OrdinaryInduction.splitDiagonalWeights, h] <;> ring
  rw [hw, haxis, haxis]
  by_cases h : Sum.elim id id p = Sum.elim id id q
  · have hp : opp p = q := by
      rcases p with i | i <;> rcases q with j | j <;> change i = j at h <;> subst j
      all_goals first | rfl | exact (hne rfl).elim
    have hq : opp q = p := by rw [← hp]; cases p <;> rfl
    simp only [if_pos h, hp, hq]
    ring
  · simp only [if_neg h]
    ring

private theorem wallCoroot_bracket {p q : Idx} (hne : p ≠ q) :
    ⁅symplecticMatrixRootVector q p, symplecticMatrixRootVector p q⁆ =
      Matrix.diagonal (w (wallCorootCoordinates p q)) := by
  rw [wallRoot_matrix hne.symm, wallRoot_matrix hne, Ring.lie_def]
  by_cases h : Sum.elim id id p = Sum.elim id id q
  · rw [if_pos h, if_pos h.symm, add_zero, add_zero, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [wallCoroot_diagonal_entry hne, h, Matrix.single_apply]
    · have hn (k : Idx) : ¬(k = i ∧ k = j) := fun he ↦ hij (he.1.symm.trans he.2)
      simp [Matrix.diagonal_apply_ne _ hij, hn]
  · have hsgn : wallPartnerSign q p = wallPartnerSign p q := by simp [wallPartnerSign, eq_comm]
    have hsq : wallPartnerSign p q * wallPartnerSign p q = 1 := by unfold wallPartnerSign; split <;> norm_num
    have hop (k : Idx) : Sum.elim id id (opp k) = Sum.elim id id k := by cases k <;> rfl
    have h₁ : p ≠ opp q := fun he ↦ h ((congrArg (Sum.elim id id) he).trans (hop q))
    have h₂ : q ≠ opp p := fun he ↦ Ne.symm h ((congrArg (Sum.elim id id) he).trans (hop p))
    have cross {u v : Idx} (huv : u ≠ v) (r s : Idx) (x y : ℝ) :
        Matrix.single r u x * Matrix.single v s y = 0 :=
      Matrix.single_mul_single_of_ne x r u v huv y
    rw [if_neg h, if_neg (Ne.symm h), hsgn]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.single_mul_single_same,
      cross h₁, cross h₁.symm, cross h₂, cross h₂.symm,
      mul_one, hsq, add_zero, zero_add]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [wallCoroot_diagonal_entry hne, if_neg h, Matrix.diagonal_apply_eq,
        Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, and_self]
      ring
    · have hn (k : Idx) : ¬(k = i ∧ k = j) := fun he ↦ hij (he.1.symm.trans he.2)
      simp [Matrix.diagonal_apply_ne _ hij, hn]

/-- The coroot for the incoming orientation of a collision, as an
element of the actual inner algebraic parabolic. -/
def zeroSignFlagStageCoroot (p q : Idx) : S := by
  let b := wallCorootCoordinates p q
  let H := (1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement b
  have hH := lemma47ComplexSplitElement_matrix b
  have hL : e H ∈ lemma47SplitLeviMatrixLie («S» := ℂ) c := by
    apply (mem_lemma47SplitLeviMatrixLie c (e H)).mpr
    intro i j hij
    rw [show (e H).val = _ from hH, Matrix.diagonal_apply_ne _ (fun he ↦ hij (congrArg (w c) he))]
  refine ⟨⟨H, hL⟩, ?_⟩
  change (e H).val.BlockTriangular (fun i ↦ -w a i)
  intro i j hij
  rw [show (e H).val = _ from hH, Matrix.diagonal_apply_ne _ (fun he ↦ (ne_of_lt hij) (by rw [he]))]

/-- A coroot has zero entries in every column outside its active
ordinary axes. -/
theorem zeroSignFlagStageCoroot_entry_eq_zero_of_away (p q i j : Idx)
    (hpj : Sum.elim id id j ≠ Sum.elim id id p)
    (hqj : Sum.elim id id j ≠ Sum.elim id id q) :
    (e (zeroSignFlagStageCoroot a c p q).val.val).val i j = 0 := by
  change (e ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement (wallCorootCoordinates p q))).val i j = 0
  rw [lemma47ComplexSplitElement_matrix]
  by_cases hij : i = j
  · subst i
    rw [Matrix.diagonal_apply_eq]
    cases p <;> cases q <;> cases j <;>
      simp_all [wallCorootCoordinates, wallSignedAxisVector, OrdinaryInduction.splitDiagonalWeights,
        Pi.single_apply]
  · exact Matrix.diagonal_apply_ne _ hij

/-- The coroot obtained from the rank-one Lie homomorphism is precisely
the element used in the normalized differential. -/
theorem zeroSignFlagWallRankOneLieHom_coroot {p q : Idx} (hc : w c p = w c q) (hne : p ≠ q) :
    zeroSignFlagWallRankOneLieHom c hc hne (TauCeti.slFinTwoBasis ℂ 2) =
      (zeroSignFlagStageCoroot a c p q).val := by
  rw [zeroSignFlagWallRankOneLieHom_basis]
  have h : ⁅wallRealRootVector q p, wallRealRootVector p q⁆ =
      lemma47OriginalSplitElement (wallCorootCoordinates p q) := by
    apply Subtype.ext
    exact wallCoroot_bracket hne
  apply Subtype.ext
  change ⁅(1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector q p, (1 : ℂ) ⊗ₜ[ℝ] wallRealRootVector p q⁆ =
    (1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement (wallCorootCoordinates p q)
  rw [LieAlgebra.ExtendScalars.bracket_tmul, h, one_mul]

private theorem wallSignedAxisVector_parameter (ν : Module.Dual ℂ (Fin n → ℂ)) (p : Idx) :
    (ν (fun i ↦ (wallSignedAxisVector p i : ℂ))).re =
      w (fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re) p := by
  cases p with
  | inl j =>
      have h : (fun i ↦ (wallSignedAxisVector (.inl j) i : ℂ)) =
          (Pi.single j 1 : Fin n → ℂ) := by
        funext i
        by_cases hi : i = j <;> simp [wallSignedAxisVector, Pi.single_apply, hi]
      rw [h] <;> rfl
  | inr j =>
      have h : (fun i ↦ (wallSignedAxisVector (.inr j) i : ℂ)) =
          -(Pi.single j 1 : Fin n → ℂ) := by
        funext i
        by_cases hi : i = j <;> simp [wallSignedAxisVector, Pi.single_apply, hi]
      rw [h, map_neg, Complex.neg_re] <;> rfl

private theorem wallCorootCoordinates_parameter (ν : Module.Dual ℂ (Fin n → ℂ)) (p q : Idx) :
    let x := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    (ν (fun i ↦ (wallCorootCoordinates p q i : ℂ))).re =
      (w x q - w x p) / (if Sum.elim id id p = Sum.elim id id q then (2 : ℝ) else 1) := by
  intro x
  let t : ℝ := if Sum.elim id id p = Sum.elim id id q then 1 / 2 else 1
  have h : (fun i ↦ (wallCorootCoordinates p q i : ℂ)) =
      (t : ℂ) • ((fun i ↦ (wallSignedAxisVector q i : ℂ)) -
        (fun i ↦ (wallSignedAxisVector p i : ℂ))) := by
    funext i
    change ((t * (wallSignedAxisVector q i - wallSignedAxisVector p i) : ℝ) : ℂ) =
      (t : ℂ) * ((wallSignedAxisVector q i : ℂ) - (wallSignedAxisVector p i : ℂ))
    rw [Complex.ofReal_mul, Complex.ofReal_sub]
  rw [h, map_smul, map_sub, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re, wallSignedAxisVector_parameter, wallSignedAxisVector_parameter]
  dsimp only [t]
  split <;> ring

/-- The actual normalized inducing differential on the incoming
coroot is the signed coroot parameter plus the modular contribution one. -/
theorem zeroSignFlagStageInner_normalizedCoroot_complex {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (ν : Module.Dual ℂ (Fin n → ℂ)) :
    let H := zeroSignFlagStageCoroot a c p q
    (zeroSignFlagStageInnerCharacter a c f hf ha ν).differential H + (M).halfDensity.differential H =
      ν (fun i ↦ (wallCorootCoordinates p q i : ℂ)) + 1 := by
  intro H
  let b := wallCorootCoordinates p q
  have hH : (e H.val.val).val = Matrix.diagonal (fun i ↦ (w b i : ℂ)) :=
    lemma47ComplexSplitElement_matrix b
  have hn : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
  have hρ := zeroSignFlagStageInner_halfDensity_diagonal a c f hf ha hpq hc hs H
    (by rw [hH]; exact Matrix.isDiag_diagonal _)
  have hw : w b q - w b p = 2 := wallCorootCoordinates_weight hn
  rw [hH, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub,
    hw] at hρ
  norm_num at hρ
  have hd : zeroSignFlagDiagonal a ha (zeroSignFlagStageInclusion a c H) = fun i ↦ (b i : ℂ) := by
    funext i
    change (e H.val.val).val (.inl i) (.inl i) = _
    rw [hH, Matrix.diagonal_apply_eq] <;> rfl
  exact (zeroSignFlagStageInner_normalizedCoroot a c f hf ha ν H hρ).trans
    (congrArg (fun z ↦ ν z + 1) hd)

/-- The real part of the normalized differential in the signed row. -/
theorem zeroSignFlagStageInner_normalizedCoroot_real {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (ν : Module.Dual ℂ (Fin n → ℂ)) :
    let H := zeroSignFlagStageCoroot a c p q
    let x := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    ((zeroSignFlagStageInnerCharacter a c f hf ha ν).differential H +
      (M).halfDensity.differential H).re =
      (w x q - w x p) / (if Sum.elim id id p = Sum.elim id id q then (2 : ℝ) else 1) + 1 := by
  intro H x
  rw [zeroSignFlagStageInner_normalizedCoroot_complex a c f hf ha hpq hc hs ν,
    Complex.add_re, wallCorootCoordinates_parameter, Complex.one_re]

theorem zeroSignWallCorootParameter_of_real (p q : Idx)
    (ν : Module.Dual ℂ (Fin n → ℂ))
    (hν : ∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) :
    let x := fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    zeroSignWallCorootParameter p q ν =
      (((OrdinaryInduction.splitDiagonalWeights x q - OrdinaryInduction.splitDiagonalWeights x p) /
        (if Sum.elim id id p = Sum.elim id id q then (2 : ℝ) else 1) : ℝ) : ℂ) := by
  intro x
  apply Complex.ext
  · rw [zeroSignWallCorootParameter, wallCorootCoordinates_parameter, Complex.ofReal_re]
  · let d := wallCorootCoordinates p q
    have hd : (fun i ↦ (d i : ℂ)) = ∑ i : Fin n, (d i : ℂ) • (Pi.single i 1 : Fin n → ℂ) := by
      funext j
      simp [Pi.single_apply]
    change (ν (fun i ↦ (d i : ℂ))).im = 0
    rw [hd, map_sum, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      show (ν (Pi.single i 1)).im = 0 from hν i, mul_zero, zero_mul, add_zero]

namespace ZeroSignWallAux

theorem zeroSignFlagStageRoot_character_zero {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q) (χ : S →ₗ⁅ℂ⁆ ℂ) :
    χ (zeroSignFlagStageRootVector a c hpq hc) = 0 := by
  let E := zeroSignFlagStageRootVector a c hpq hc
  let H := zeroSignFlagStageCoroot a c p q
  have hne : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
  have he : ⁅H, E⁆ = (2 : ℂ) • E := by
    apply Subtype.ext
    change ⁅H.val, zeroSignFlagWallLeviRoot c hc⁆ = (2 : ℂ) • zeroSignFlagWallLeviRoot c hc
    rw [← zeroSignFlagWallRankOneLieHom_coroot a c hc hne, zeroSignFlagWallRankOneLieHom_basis]
    exact wallLeviRoot_double_bracket c hc hne
  have h := congrArg χ he
  rw [LieHom.map_lie, map_smul, smul_eq_mul] at h
  change χ H * χ E - χ E * χ H = 2 * χ E at h
  rw [mul_comm (χ H), sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end ZeroSignWallAux

set_option cleanup.letToHave false in
set_option maxHeartbeats 600000 in
/-- Ordinary inducing evaluation on the upper triangular subalgebra of
the actual wall rank-one algebra. The character on the original compact
sign group is retained on the coefficient. -/
theorem zeroSignFlagStageInner_upperTriangular_evaluation {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (ν : Module.Dual ℂ (Fin n → ℂ)) (Z : Representations.{0} T)
    (hne : p ≠ q) (Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (hY : Y.val 1 0 = 0) :
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    let ε := (M).parameterEvaluation hQ ξ Z
    ε.comp (X.action (zeroSignFlagWallRankOneLieHom c hc hne Y)) =
      ((ν (fun i ↦ (wallCorootCoordinates p q i : ℂ)) + 1) * Y.val 0 0) • ε := by
  intro ξ hQ X ε
  let b := TauCeti.slFinTwoBasis ℂ
  let E := zeroSignFlagStageRootVector a c hpq hc
  let H := zeroSignFlagStageCoroot a c p q
  let U : S := Y.val 0 1 • E + Y.val 0 0 • H
  have hdecomp : Y = Y.val 0 1 • b 0 + Y.val 0 0 • b 2 := by
    apply Subtype.ext
    change Y.val = Y.val 0 1 • (TauCeti.slFinTwoBasis ℂ 0).val +
      Y.val 0 0 • (TauCeti.slFinTwoBasis ℂ 2).val
    rw [TauCeti.slFinTwoBasis_apply, TauCeti.slFinTwoBasis_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hY]
  have hU : zeroSignFlagWallRankOneLieHom c hc hne Y = U.val := by
    have h₀ : zeroSignFlagWallRankOneLieHom c hc hne (b 0) = E.val :=
      zeroSignFlagWallRankOneLieHom_basis c hc hne 0
    have h₂ : zeroSignFlagWallRankOneLieHom c hc hne (b 2) = H.val :=
      zeroSignFlagWallRankOneLieHom_coroot a c hc hne
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, h₀, h₂] <;> rfl
  let μ : S →ₗ⁅ℂ⁆ ℂ := ξ.differential
  let ρ : S →ₗ⁅ℂ⁆ ℂ := (M).halfDensity.differential
  have hρ : μ H + ρ H =
      ν (fun i ↦ (wallCorootCoordinates p q i : ℂ)) + 1 :=
    zeroSignFlagStageInner_normalizedCoroot_complex a c f hf ha hpq hc hs ν
  have hEξ : μ E = 0 := zeroSignFlagStageRoot_character_zero a c hpq hc μ
  have hEρ : ρ E = 0 := zeroSignFlagStageRoot_character_zero a c hpq hc ρ
  have hχ : ρ U + μ U =
      (ν (fun i ↦ (wallCorootCoordinates p q i : ℂ)) + 1) * Y.val 0 0 := by
    simp only [U, map_add, map_smul, hEξ, hEρ, smul_eq_mul, mul_zero, zero_add]
    rw [← mul_add, add_comm (ρ H), hρ, mul_comm]
  exact normalizedEvaluation_kernel (M) hQ ξ Z U
    (zeroSignFlagWallRankOneLieHom c hc hne Y) hU rfl _ hχ

end WallRoot

end ClassicalFPP.SectionFour
