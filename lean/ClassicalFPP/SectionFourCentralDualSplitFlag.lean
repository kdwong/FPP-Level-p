import ClassicalFPP.SectionFourCentralDualOrdinary
import ClassicalFPP.SectionFourZeroPrincipalStages

/-! Transport on a split flag with no equality between opposite
coordinate halves. In this frame the dual involution fixes both
the inducing compact group and the entire inducing Levi. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option maxHeartbeats 650000

open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {r : ℕ} (d : Fin r → ℝ)
local notation "A" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
local notation "B" => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d)
local notation "𝔤" => (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ)
local notation "P₀" => originalSymplecticCartanPair r
local notation "P" => (P₀).pairCoordinates
local notation "N" => lemma47SplitNormalizedData d
local notation "ZL" => lemma47SplitLeviPair d
local notation "Q" => lemma47OriginalSplitParabolicLie r d
local notation "Φ" => centralDualCompactCoordinate r
local notation "J" => centralDualLie r
local notation "F" => centralDualFunctor r
local notation "e" => symplecticComplexification (I := Fin r)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) d

private theorem centralDualMatrix_entry_zero {S : Type*} [CommRing S]
    (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) S) (i j : Fin r ⊕ Fin r)
    (h : X i j = 0) : centralDualMatrix r X i j = 0 := by
  rw [centralDualMatrix_blocks]
  cases i <;> cases j
  · exact h
  · exact (congrArg Neg.neg h).trans neg_zero
  · exact (congrArg Neg.neg h).trans neg_zero
  · exact h

private theorem centralDualMatrix_eq_of_no_cross {S : Type*} [CommRing S]
    (hcross : ∀ i j : Fin r, w (.inl i) ≠ w (.inr j))
    (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) S)
    (hX : ∀ i j, w i ≠ w j → X i j = 0) :
    centralDualMatrix r X = X := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rw [centralDualMatrix_blocks]
    rfl
  · have h := hX (.inl i) (.inr j) (hcross i j)
    rw [centralDualMatrix_entry_zero X _ _ h, h]
  · have h := hX (.inr i) (.inl j) (Ne.symm (hcross j i))
    rw [centralDualMatrix_entry_zero X _ _ h, h]
  · rw [centralDualMatrix_blocks]
    rfl

private theorem centralDual_splitFlag_mem {z : 𝔤} (hz : z ∈ Q) : J z ∈ Q := by
  change (e (J z)).val.BlockTriangular (fun i ↦ -w i)
  intro i j hij
  rw [centralDualLie_matrix]
  exact centralDualMatrix_entry_zero (e z).val i j
    (show (e z).val i j = 0 from hz hij)

def centralDual_splitFlagEquiv : Q ≃ₗ⁅ℂ⁆ Q where
  toFun x := ⟨J x.val, centralDual_splitFlag_mem d x.property⟩
  invFun x := ⟨J x.val, centralDual_splitFlag_mem d x.property⟩
  left_inv x := Subtype.ext (centralDualLie_involutive r x.val)
  right_inv x := Subtype.ext (centralDualLie_involutive r x.val)
  map_add' x y := Subtype.ext (map_add J x.val y.val)
  map_smul' z x := Subtype.ext (map_smul J z x.val)
  map_lie' {x y} := Subtype.ext (LieEquiv.map_lie J x.val y.val)

variable (hcross : ∀ i j : Fin r,
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) d (.inl i) ≠
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) d (.inr j))

include hcross

/-- The reflected projection is the same Levi element on every block,
including the two-dimensional blocks carrying discrete planes. -/
theorem centralDual_splitFlag_projection (X : Q) :
    lemma47OriginalSplitLeviProjection r d (centralDual_splitFlagEquiv d X) =
      lemma47OriginalSplitLeviProjection r d X := by
  apply Subtype.ext
  apply (e).injective
  apply Subtype.ext
  ext i j
  refine (lemma47OriginalSplitLeviProjection_entry r d (centralDual_splitFlagEquiv d X) i j).trans
    (Eq.trans ?_ (lemma47OriginalSplitLeviProjection_entry r d X i j).symm)
  by_cases hij : w i = w j
  · simp only [if_pos hij]
    change (e (J X.val)).val i j = _
    rw [centralDualLie_matrix, centralDualMatrix_blocks]
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact False.elim (hcross i j hij)
    · exact False.elim (hcross j i hij.symm)
    · rfl
  · simp only [if_neg hij]

/-- Reflection fixes the full rational inducing restriction, including
the disconnected orthogonal reflection of each plane. -/
theorem centralDual_splitFlag_restriction :
    (lemma47SplitCompactComplexRestriction d).comp (Φ).toBialgHom =
      lemma47SplitCompactComplexRestriction d := by
  let R := lemma47SplitCompactComplexRestriction d
  let U := lemma47SplitCompactComplexGenericMatrix d
  have hU : ∀ i j, w i ≠ w j → U i j = 0 := by
    let q := AlgHom.id ℂ B
    have h := (lemma47SplitCompactPointsEquiv d q).property.2.2
    have hq : (lemma47SplitCompactPointsEquiv d q).val = U :=
      lemma47SplitCompactPointsEquiv_matrix d q
    rw [hq, lemma47ComplexSplitElement_matrix] at h
    have hdiag :
        (Matrix.diagonal (fun i ↦ (algebraMap ℝ ℂ) (w i))).map (algebraMap ℂ B) =
          Matrix.diagonal (fun i ↦ (algebraMap ℝ B) (w i)) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij, IsScalarTower.algebraMap_apply ℝ ℂ B]
    rw [hdiag] at h
    exact (commute_realDiagonal_iff_support w U).mp h
  have hh : R.toAlgHom.comp (Φ).toAlgEquiv.toAlgHom = R.toAlgHom := by
    apply compactComplexCoordinate_ext r
    change ((compactComplexDefiningMatrix r).map Φ).map R =
      (compactComplexDefiningMatrix r).map R
    rw [centralDualCompactCoordinate_matrix, centralDualMatrix_map]
    change centralDualMatrix r ((compactComplexDefiningMatrix r).map R.toAlgHom) =
      (compactComplexDefiningMatrix r).map R.toAlgHom
    rw [lemma47SplitCompactComplexGenericMatrix_restriction]
    exact centralDualMatrix_eq_of_no_cross d hcross U hU
  exact DFunLike.ext _ _ (AlgHom.congr_fun hh)

-- The projection determines the kernel and hence the normalized half-density.
omit hcross in
private theorem fixedProjection_existsIso
    {D l : Type} [CommRing D] [HopfAlgebra ℂ D] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates D l} [L.Presentation] (M : OrdinaryInduction.NormalizedData P L)
    (χ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (j : M.parabolicData.parabolic ≃ₗ⁅ℂ⁆ M.parabolicData.parabolic)
    (hD : AlgebraicPointsSeparate D)
    (hj : ∀ X : M.parabolicData.parabolic, J X.val = (j X).val)
    (hR : M.parabolicData.compact.coordinate.comp (Φ).toBialgHom =
      M.parabolicData.compact.coordinate)
    (hp : ∀ X, M.parabolicData.projection (j X) = M.parabolicData.projection X)
    (hχ : ∀ X, χ.differential (j X) = χ.differential X) :
    OrdinaryTransportEvaluation P (Φ).toBialgHom (J).toLieHom
      (centralDualPair_inclusion r) (centralDualPair_adjoint r) (compactCoordinateAlgebraicPointsSeparate r)
      (P₀).preservesBracket M M χ χ Z := by
  refine centralDualOrdinary_existsIso M M χ χ Z (BialgEquiv.refl ℂ D) j hD hj
    (hR.trans (BialgHom.id_comp M.parabolicData.compact.coordinate).symm) ?_ ?_
  · intro X
    apply LinearMap.ext
    intro v
    have hd := M.halfDensity_eq_of_conjugate_kernel M J j hj (fun Y ↦ by rw [hp Y]) X
    refine (M.parameterFibre_action χ Z X v).trans
      (Eq.trans ?_ (M.parameterFibre_action χ Z (j X) v).symm)
    rw [hp X, hd, hχ X]
  · let W := pairCharacterTwist χ (M.inflationFunctor.obj Z)
    apply TauCeti.Comodule.ext
    change W.coact = (TensorProduct.map LinearMap.id LinearMap.id).comp W.coact
    rw [TensorProduct.map_id, LinearMap.id_comp]

omit hcross in
private theorem splitFlag_fixed_differential (φ : ℝ → ℂ) (hφ : ∀ x, φ (-x) = -φ x)
    (X : Q) : (zeroPrincipalStageParameter d φ).differential (centralDual_splitFlagEquiv d X) =
      (zeroPrincipalStageParameter d φ).differential X := by
  rw [zeroPrincipalStageParameter_differential d φ hφ, zeroPrincipalStageParameter_differential d φ hφ]
  apply Finset.sum_congr rfl
  intro i _
  change φ (d i) * (e (J X.val)).val (.inl i) (.inl i) =
    φ (d i) * (e X.val).val (.inl i) (.inl i)
  rw [centralDualLie_matrix, centralDualMatrix_blocks]
  rfl

/-- In the diagonal split frame every inducing module is unchanged by
the dual involution. The normalized ordinary isomorphism commutes with
the identity evaluation on that very inducing module. -/
theorem centralDual_splitFlag_existsIso (hB : AlgebraicPointsSeparate B)
    (Z : Representations.{0} ZL) (φ : ℝ → ℂ) (hφ : ∀ x, φ (-x) = -φ x) :
    OrdinaryTransportEvaluation P (Φ).toBialgHom (J).toLieHom
      (centralDualPair_inclusion r) (centralDualPair_adjoint r) (compactCoordinateAlgebraicPointsSeparate r)
      (P₀).preservesBracket (N) (N) (zeroPrincipalStageParameter d φ) (zeroPrincipalStageParameter d φ) Z :=
  fixedProjection_existsIso (r := r) (N) (zeroPrincipalStageParameter d φ) Z
    (centralDual_splitFlagEquiv d) hB (fun _ ↦ rfl)
    (centralDual_splitFlag_restriction d hcross) (centralDual_splitFlag_projection d hcross)
    (splitFlag_fixed_differential d φ hφ)

omit hcross in
private theorem quotientAlongFixedFrame {D l : Type} [CommRing D] [Bialgebra ℂ D]
    [LieRing l] [LieAlgebra ℂ l] {R : GKCoordinates D l} [R.Presentation]
    (u : Representations.{0} R ≌ Representations.{0} R)
    {X Y W : Representations.{0} R} (q : X ⟶ Y) (hq : Function.Surjective (Representations.linearMap q))
    (f : X ≅ W) (i : u.functor.obj W ≅ W) :
    ∃ (v : u.functor.obj X ≅ X) (q' : X ⟶ u.functor.obj Y),
      Function.Surjective (Representations.linearMap q') ∧ v.hom ≫ q' = u.functor.map q := by
  letI : Epi q := Representations.epi_of_surjective q hq
  let v := ((u.functor.mapIso f).trans i).trans f.symm
  exact ⟨v, v.inv ≫ u.functor.map q, Representations.surjective_of_epi _, v.hom_inv_id_assoc _⟩

/-- Transfer the diagonal-frame comparison through the given
mixed-frame isomorphism. The mixed-frame quotient at zero is carried
as a morphism, with the same target transported by the dual functor. -/
theorem centralDual_mixedQuotient_of_frame (hB : AlgebraicPointsSeparate B)
    (Z : Representations.{0} ZL) (φ : ℝ → ℂ) (hφ : ∀ x, φ (-x) = -φ x)
    {S Y : Representations.{0} P} (q : S ⟶ Y)
    (hq : Function.Surjective (Representations.linearMap q))
    (E : S ≅ (((N).parameterFunctor (zeroPrincipalStageParameter d φ) (P₀).preservesBracket).obj Z)) :
    ∃ (I : (F).obj S ≅ S) (q' : S ⟶ (F).obj Y),
      Function.Surjective (Representations.linearMap q') ∧ I.hom ≫ q' = (F).map q := by
  obtain ⟨I, _⟩ := centralDual_splitFlag_existsIso d hcross hB Z φ hφ
  exact quotientAlongFixedFrame (centralDualEquivalence r) (X := S) (Y := Y) q hq E I

end ClassicalFPP.SectionFour
