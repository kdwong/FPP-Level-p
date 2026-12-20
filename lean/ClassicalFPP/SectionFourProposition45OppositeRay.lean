import ClassicalFPP.SectionFourProposition45OrdinaryRay
import ClassicalFPP.SectionFourOrdinaryOppositeTransport
import ClassicalFPP.OrdinaryOuterRealParabolic
import ClassicalFPP.SectionFourZeroPrincipalHaarTrace
import ClassicalFPP.SectionFourZeroSignFlagInduction
import ClassicalFPP.SectionFourOrdinaryFlagComparison
import ClassicalFPP.SectionFourOrdinaryCompactChangeOfBasis
import ClassicalFPP.SectionFourOrdinaryDiagonalCompactSeparation

/-! The algebraic opposite parabolics on both rays of Proposition 4.5. -/

noncomputable section

-- Retain shared dependent types in the parameterized compact actions.
set_option cleanup.letToHave false
set_option Elab.async false
set_option maxHeartbeats 500000

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

section Frame

variable {r s : ℕ} (hs : 2 * s ≤ r)

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r
local notation "P" => originalSymplecticCartanPair r
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "C" => centralRealCartanChange s hs
local notation "e" => symplecticComplexification (I := Fin r)

/-- The real change of split frame is itself an algebraic compact point. -/
def centralOrdinaryFramePoint : WithConv (A →ₐ[ℂ] ℂ) :=
  WithConv.toConv (compactComplexCoordinateEval r ((C).val.map (algebraMap ℝ ℂ))
    (SymplecticGroup.map_mem (C).property (algebraMap ℝ ℂ)) (by
      rw [← Matrix.transpose_map, ← Matrix.map_mul, centralRealCartanChange_orthogonal s hs]
      exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)))

theorem centralOrdinaryFramePoint_matrix :
    (compactSymplecticDefiningPoints r (centralOrdinaryFramePoint hs)).val.val =
      (C).val.map (algebraMap ℝ ℂ) := by
  rw [compactSymplecticDefiningPoints_matrix]
  exact compactComplexCoordinateEval_matrix r _ _ _

private theorem centralOrdinaryFrameMatrix_inv_mul :
    (C⁻¹).val.map (algebraMap ℝ ℂ) * (C).val.map (algebraMap ℝ ℂ) = 1 := by
  have h := congrArg (fun z : Matrix.symplecticGroup (Fin r) ℝ ↦ z.val.map (algebraMap ℝ ℂ))
    (inv_mul_cancel C)
  simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, Matrix.map_mul,
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)] using h

theorem centralOrdinaryFramePoint_inv_matrix :
    (compactSymplecticDefiningPoints r (centralOrdinaryFramePoint hs)⁻¹).val.val =
      (C⁻¹).val.map (algebraMap ℝ ℂ) := by
  let c := (C).val.map (algebraMap ℝ ℂ)
  let d := (C⁻¹).val.map (algebraMap ℝ ℂ)
  let p := centralOrdinaryFramePoint hs
  let E := compactSymplecticDefiningPoints r
  have h : c * (E p⁻¹).val.val = 1 := by
    have hp : E p * E p⁻¹ = 1 :=
      (map_mul E p p⁻¹).symm.trans ((congrArg E (mul_inv_cancel p)).trans (map_one E))
    have h₁ := congrArg (fun k : symplecticComplexCompact (I := Fin r) ↦ k.val.val) hp
    change (C).val.map (algebraMap ℝ ℂ) * _ = _
    rw [← centralOrdinaryFramePoint_matrix hs]
    exact h₁
  change (E p⁻¹).val.val = d
  calc
    _ = (d * c) * (E p⁻¹).val.val := by rw [centralOrdinaryFrameMatrix_inv_mul hs, Matrix.one_mul]
    _ = d := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

private theorem framePoint_matrix_comp {B : Type} [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (b : B →ₐ[ℂ] ℂ) :
    (compactSymplecticDefiningPoints r (WithConv.toConv (b.comp f))).val.val =
      ((compactComplexDefiningMatrix r).map f).map b :=
  compactSymplecticDefiningPoints_matrix r _

/-- In corresponding compact points, the matrix on each original
ordinary factor is the indicated block in the split frame. -/
theorem centralOrdinaryFramePoint_fibreMatrix
    (b : (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) →ₐ[ℂ] ℂ)
    (a : WithConv (A →ₐ[ℂ] ℂ))
    (h : centralOrdinaryFramePoint hs * a =
      WithConv.toConv (b.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom) *
        centralOrdinaryFramePoint hs)
    (q : Fin (r - s)) :
    (centralOrdinaryComplexFiberCoefficient s hs q).map b =
      ((compactComplexDefiningMatrix r).map a.ofConv).submatrix
        (fun i : {i : Fin r // centralSplitAxis s hs i = q} ↦ Sum.inl i.val)
        (fun i : {i : Fin r // centralSplitAxis s hs i = q} ↦ Sum.inl i.val) := by
  let B := ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let c := (C).val.map (algebraMap ℝ ℂ)
  let d := (C⁻¹).val.map (algebraMap ℝ ℂ)
  let M := (compactComplexDefiningMatrix r).map a.ofConv
  let N := (centralOriginalOrdinaryComplexGenericMatrix s hs).map b
  have hC : c * M = N * c := by
    have he := congrArg (fun p ↦ (compactSymplecticDefiningPoints r p).val.val) h
    rw [map_mul, map_mul] at he
    change (compactSymplecticDefiningPoints r (centralOrdinaryFramePoint hs)).val.val *
      (compactSymplecticDefiningPoints r a).val.val =
      (compactSymplecticDefiningPoints r (WithConv.toConv
        (b.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom))).val.val *
        (compactSymplecticDefiningPoints r (centralOrdinaryFramePoint hs)).val.val at he
    rw [centralOrdinaryFramePoint_matrix hs, compactSymplecticDefiningPoints_matrix,
      framePoint_matrix_comp, ← centralOriginalOrdinaryComplexGenericMatrix_restriction] at he
    exact he
  have hM : d * N * c = M := by
    rw [Matrix.mul_assoc, ← hC, ← Matrix.mul_assoc, centralOrdinaryFrameMatrix_inv_mul hs, Matrix.one_mul]
  ext i j
  change b ((d.map (algebraMap ℂ B) * centralOriginalOrdinaryComplexGenericMatrix s hs *
    c.map (algebraMap ℂ B)) (.inl i.val) (.inl j.val)) = M (.inl i.val) (.inl j.val)
  have hconst (L : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) :
      (L.map (algebraMap ℂ B)).map b = L := by
    ext i j
    exact b.commutes _
  have he : (d.map (algebraMap ℂ B) * centralOriginalOrdinaryComplexGenericMatrix s hs *
      c.map (algebraMap ℂ B)).map b = M := by
    rw [Matrix.map_mul, Matrix.map_mul, hconst, hconst]
    exact hM
  exact congrArg (fun L : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ ↦ L (.inl i.val) (.inl j.val)) he

private theorem frameMatrix_map_comp {I D D' : Type} [CommRing D] [CommRing D']
    [Algebra ℂ D] [Algebra ℂ D'] (M : Matrix I I D) (u : D ≃ₐ[ℂ] D') (q : D' →ₐ[ℂ] ℂ) :
    M.map (q.comp u.toAlgHom) = (M.map u).map q := rfl

set_option maxHeartbeats 850000 in
/-- The point maps of the full inducing compact subgroups agree under
conjugation by the same frame point as the Lie algebras. -/
theorem centralOrdinaryFramePoint_compactConjugacy
    (q : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (centralRegularSplitCoefficient s hs)) →ₐ[ℂ] ℂ) :
    centralOrdinaryFramePoint hs * WithConv.toConv
        (q.comp (lemma47SplitCompactComplexRestriction (centralRegularSplitCoefficient s hs)).toAlgHom) =
      WithConv.toConv ((q.comp (centralOrdinaryCompactDiagonalComplexEquiv s hs).toAlgHom).comp
        (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom) * centralOrdinaryFramePoint hs := by
  let F := compactSymplecticDefiningPoints r
  let k := centralOrdinaryFramePoint hs
  let x := centralRegularSplitCoefficient s hs
  let E := centralOrdinaryCompactDiagonalComplexEquiv s hs
  let Q := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
  let c := (C).val.map (algebraMap ℝ ℂ)
  let d := (C⁻¹).val.map (algebraMap ℝ ℂ)
  let M := (lemma47SplitCompactComplexGenericMatrix x).map q
  let p₀ := WithConv.toConv ((q.comp E.toAlgHom).comp
    (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom)
  let p₁ := WithConv.toConv (q.comp (lemma47SplitCompactComplexRestriction x).toAlgHom)
  have h₁ : (F p₁).val.val = M := by
    exact (framePoint_matrix_comp (lemma47SplitCompactComplexRestriction x).toAlgHom q).trans
      (congrArg (fun U ↦ Matrix.map U q) (lemma47SplitCompactComplexGenericMatrix_restriction x))
  have h₀ : (F p₀).val.val = c * M * d := by
    refine (framePoint_matrix_comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom
      (q.comp E.toAlgHom)).trans ?_
    rw [← centralOriginalOrdinaryComplexGenericMatrix_restriction, frameMatrix_map_comp,
      centralOrdinaryCompactDiagonalComplexEquiv_matrix, Matrix.map_mul, Matrix.map_mul]
    have h (W : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :
        (W.map (algebraMap ℝ Q)).map q = W.map (algebraMap ℝ ℂ) := by
      ext i j
      exact (q.restrictScalars ℝ).commutes (W i j)
    rw [h, h]
  change k * p₁ = p₀ * k
  apply compactSymplecticDefiningPoints_injective r
  rw [map_mul, map_mul]
  apply Subtype.ext
  apply Subtype.ext
  change (F k).val.val * (F p₁).val.val = (F p₀).val.val * (F k).val.val
  rw [centralOrdinaryFramePoint_matrix, h₁, h₀]
  change c * M = (c * M * d) * c
  rw [Matrix.mul_assoc (c * M), centralOrdinaryFrameMatrix_inv_mul hs, Matrix.mul_one]

/-- Conjugation identifies two subgroups, hence induces a homomorphism
on their point groups. -/
private def frameConjugationHom {U V W : Type} [Group U] [Group V] [Group W]
    (f : U → V) (i : V →* W) (j : U →* W) (hi : Function.Injective i)
    (k : W) (hc : ∀ u, k * j u = i (f u) * k) : U →* V := by
  let l := (MulAut.conj k).toMonoidHom.comp j
  have he (u : U) : i (f u) = l u := by
    change i (f u) = k * j u * k⁻¹
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
  exact { toFun := f
          map_one' := hi ((he 1).trans ((map_one l).trans (map_one i).symm))
          map_mul' := fun x y ↦ hi (by rw [he, map_mul, map_mul, he, he]) }

/-- The compact change of coordinates also preserves comultiplication
and counit. Hence it transports rational compact coactions. -/
def centralOrdinaryFrameCompactEquiv :
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) ≃ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate (centralRegularSplitCoefficient s hs)) := by
  let B := ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
  let d := centralRegularSplitCoefficient s hs
  let O := ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
  let E := centralOrdinaryCompactDiagonalComplexEquiv s hs
  let k := centralOrdinaryFramePoint hs
  let i₀ := BialgHom.mapDomain («A» := ℂ) (centralOriginalOrdinaryComplexRestriction s hs)
  let i₁ := BialgHom.mapDomain («A» := ℂ) (lemma47SplitCompactComplexRestriction d)
  let f (q : WithConv (O →ₐ[ℂ] ℂ)) : WithConv (B →ₐ[ℂ] ℂ) :=
    WithConv.toConv (q.ofConv.comp E.toAlgHom)
  have hi : Function.Injective i₀ := BialgHom.mapDomain_injective_of_surjective _
    (centralOriginalOrdinaryComplexRestriction_surjective s hs)
  let F := frameConjugationHom f i₀ i₁ hi k (fun q ↦
    centralOrdinaryFramePoint_compactConjugacy hs q.ofConv)
  have hO : AlgebraicPointsSeparate O := by
    intro a b hab
    exact centralOrdinaryDiagonalCompactRealPoints_separating s hs a b (fun q ↦ hab (complexPoint _ q))
  exact bialgEquivOfPointMultiplication E hO F (fun _ ↦ rfl)

theorem centralOrdinaryFrameCompactEquiv_toAlgEquiv :
    (centralOrdinaryFrameCompactEquiv hs).toAlgEquiv = centralOrdinaryCompactDiagonalComplexEquiv s hs := rfl

private theorem framePoint_comp_trans {D D' D'' : Type}
    [CommRing D] [Bialgebra ℂ D] [CommRing D'] [Bialgebra ℂ D']
    [CommRing D''] [Bialgebra ℂ D''] (u : D ≃ₐc[ℂ] D') (v : D' ≃ₐc[ℂ] D'')
    (q : D'' →ₐ[ℂ] ℂ) :
    q.comp (u.trans v).toAlgEquiv.toAlgHom =
      (q.comp v.toAlgEquiv.toAlgHom).comp u.toAlgEquiv.toAlgHom := rfl

/-- The compact inducing coefficient can be transported to any diagonal
flag whose signed equality classes are those of the ordinary Levi. -/
theorem exists_centralOrdinaryFrameCompactEquiv (a : Fin r → ℝ)
    (ha : ∀ i j : Fin r ⊕ Fin r,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) a j ↔ centralRegularSplitSameBlock s hs i j) :
    ∃ E : (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) ≃ₐc[ℂ]
      (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a),
      ∀ q : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a) →ₐ[ℂ] ℂ,
        centralOrdinaryFramePoint hs * WithConv.toConv
            (q.comp (lemma47SplitCompactComplexRestriction a).toAlgHom) =
          WithConv.toConv ((q.comp E.toAlgEquiv.toAlgHom).comp
            (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom) * centralOrdinaryFramePoint hs := by
  let d := centralRegularSplitCoefficient s hs
  have h (i j : Fin r ⊕ Fin r) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) a j :=
    (centralRegularSplitWeights_eq_iff_sameBlock s hs i j).trans (ha i j).symm
  obtain ⟨J, hJ⟩ := exists_lemma47SplitCompactEquiv_of_same_blocks d a h
  refine ⟨(centralOrdinaryFrameCompactEquiv hs).trans J, fun q ↦ ?_⟩
  have hj : J.toBialgHom.toAlgHom.comp (lemma47SplitCompactComplexRestriction d).toAlgHom =
      (lemma47SplitCompactComplexRestriction a).toAlgHom :=
    congrArg BialgHom.toAlgHom hJ
  have he := centralOrdinaryFramePoint_compactConjugacy hs (q.comp J.toAlgEquiv.toAlgHom)
  have hq : q.comp (lemma47SplitCompactComplexRestriction a).toAlgHom =
      (q.comp J.toAlgEquiv.toAlgHom).comp (lemma47SplitCompactComplexRestriction d).toAlgHom := by
    rw [← hj, AlgHom.comp_assoc]
    rfl
  rw [hq, framePoint_comp_trans, centralOrdinaryFrameCompactEquiv_toAlgEquiv hs]
  exact he

/-- Conjugation carries the diagonal coordinates into the actual real
split frame of the discrete-plane datum. -/
theorem centralOrdinaryFramePoint_adjoint (X : g) :
    centralRealSplitCoordinates s hs
      (atPoint (centralOrdinaryFramePoint hs).ofConv (P).algebraicPair.adjoint X) = e X := by
  apply Subtype.ext
  rw [centralRealSplitCoordinates_matrix]
  change _ * (e (atPoint (centralOrdinaryFramePoint hs).ofConv (compactOriginalAdjoint r) X)).val * _ = _
  rw [compactOriginalAdjoint_atPoint, centralOrdinaryFramePoint_matrix, centralOrdinaryFramePoint_inv_matrix]
  let c := (C).val.map (algebraMap ℝ ℂ)
  let d := (C⁻¹).val.map (algebraMap ℝ ℂ)
  change d * (c * (e X).val * d) * c = (e X).val
  calc
    _ = (d * c) * (e X).val * (d * c) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [centralOrdinaryFrameMatrix_inv_mul hs, Matrix.one_mul, Matrix.mul_one]

/-- The Cartan involution is negative transpose also in the mixed
split frame. The change of frame is a compact point and commutes with
the point representing the Cartan involution. -/
theorem centralOrdinaryFrame_cartan_matrix (X : g) :
    (centralRealSplitCoordinates s hs (complexificationLieEquiv (P).theta X)).val =
      -(centralRealSplitCoordinates s hs X).val.transpose := by
  let k := centralOrdinaryFramePoint hs
  let j := originalCartanCompactPoint r
  have h (Y : g) : centralRealSplitCoordinates s hs Y = e (atPoint k⁻¹.ofConv (P).adjoint Y) := by
    rw [← centralOrdinaryFramePoint_adjoint hs, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  have hθ (Y : g) : atPoint k⁻¹.ofConv (P).adjoint (complexificationLieEquiv (P).theta Y) =
      complexificationLieEquiv (P).theta (atPoint k⁻¹.ofConv (P).adjoint Y) := by
    rw [← originalCartanCompactPoint_adjoint r Y, ← originalCartanCompactPoint_adjoint r (atPoint k⁻¹.ofConv (P).adjoint Y)]
    change atPoint k⁻¹.ofConv (P).adjoint (atPoint j.ofConv (P).adjoint Y) =
      atPoint j.ofConv (P).adjoint (atPoint k⁻¹.ofConv (P).adjoint Y)
    rw [← atPoint_convMul, ← atPoint_convMul, originalCartanCompactPoint_central r]
  rw [h, h, hθ]
  exact symplecticComplexification_theta (P).theta (fun _ ↦ rfl) _

/-- The same parabolic expressed in the diagonal and mixed frames. -/
def centralOrdinaryFrameParabolicEquiv (a : Fin r → ℝ) :
    lemma47OriginalSplitParabolicLie r a ≃ₗ⁅ℂ⁆
      (lemma47SplitParabolicMatrixLie (S := ℂ) a).comap (centralRealSplitCoordinates s hs).toLieHom := by
  let f := (e).trans (centralRealSplitCoordinates s hs).symm
  apply f.ofSubalgebras
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    change centralRealSplitCoordinates s hs (f Y) ∈ lemma47SplitParabolicMatrixLie (S := ℂ) a
    simp only [f, LieEquiv.trans_apply, LieEquiv.apply_symm_apply]
    exact hY
  · intro hX
    refine ⟨f.symm X, ?_, f.apply_symm_apply X⟩
    change e (f.symm X) ∈ lemma47SplitParabolicMatrixLie (S := ℂ) a
    simp only [f, LieEquiv.symm_trans, LieEquiv.symm_symm, LieEquiv.trans_apply,
      LieEquiv.apply_symm_apply]
    exact hX

theorem centralOrdinaryFrameParabolicEquiv_val (a : Fin r → ℝ)
    (X : lemma47OriginalSplitParabolicLie r a) :
    (centralOrdinaryFrameParabolicEquiv hs a X).val =
      atPoint (centralOrdinaryFramePoint hs).ofConv (P).algebraicPair.adjoint X.val := by
  apply (centralRealSplitCoordinates s hs).injective
  exact ((centralRealSplitCoordinates s hs).apply_symm_apply (e X.val)).trans
    (centralOrdinaryFramePoint_adjoint hs X.val).symm

end Frame

/-- The comparison normalized by evaluation, viewed just as an isomorphism. -/
private def oppositeInductionIso
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : AlgebraicPair A g} {L : AlgebraicPair B l}
    {N N' : OrdinaryInduction.NormalizedData P L}
    {hP : EnvelopingCoaction.PreservesBracket P.adjoint}
    {χ : PairCharacter N.parabolicData.parabolicPair}
    {χ' : PairCharacter N'.parabolicData.parabolicPair} {Z : PairModule.{0} L}
    {k : WithConv (A →ₐ[ℂ] ℂ)} (h : OppositeInductionComparison N N' hP χ χ' Z k) :
    (N.parameterFunctor χ hP).obj Z ≅ (N'.parameterFunctor χ' hP).obj Z :=
  Classical.choose h

section Planes

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hp : 0 < s)
  (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hp η hη hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "P" => originalSymplecticCartanPair r

variable (J : OrdinaryInduction.SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hp η hη hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η)) (Z : PairModule.{0} J.leviPair)

private theorem centralSignOrdinaryGrading_theta :
    complexificationLieEquiv (P).theta J.ordinaryGrading.val = -J.ordinaryGrading.val := by
  rw [← (G).theta_include, J.ordinaryGrading_noncompact]
  rfl

local notation "N" => J.data.outer
local notation "H" => J.ordinaryGrading.val
local notation "ht" => centralSignOrdinaryGrading_theta hs hp η hη hlen hform J
local notation "hD" => J.outerParabolic_eq_nonnegativeAdjoint
local notation "χ" oppositeParameter => J.data.outerSplit.character oppositeParameter

/-- Normalized datum of the actual opposite parabolic of the chosen
discrete-plane induction. Its coefficient is the Cartan transport
of the original coefficient. -/
abbrev centralSignOppositeNormalizedData := originalOrdinaryOppositeData r N H ht hD

/-- The opposite datum carries the negative continuous differential
in the Cartan-conjugate presentation. -/
abbrev centralSignOppositeCharacter (oppositeParameter : Module.Dual ℂ (G).splitSpace) :=
  originalOrdinaryOppositeParameter r N H ht hD (χ (-oppositeParameter))

theorem centralSignOppositeCharacter_differential (oppositeParameter : Module.Dual ℂ (G).splitSpace)
    (X : (centralSignOppositeNormalizedData hs hp η hη hlen hform J).parabolicData.parabolic) :
    (centralSignOppositeCharacter hs hp η hη hlen hform J oppositeParameter).differential X =
      -oppositeParameter (J.splitProjection (complexificationLieEquiv (P).theta X.val)) := by
  let Y := originalOrdinaryOppositeEquiv r N H ht hD X
  have hp₀ := (J.outer_split Y).trans
    (congrArg J.splitProjection (originalOrdinaryOppositeEquiv_val r N H ht hD X).symm)
  exact (J.data.outerSplit.differential (-oppositeParameter) Y).trans
    (congrArg (-oppositeParameter) hp₀)

/-- Restriction of the Cartan involution to the common ordinary Levi. -/
def centralSignCartanOnLevi : (G).levi →ₗ⁅ℂ⁆ (G).levi := by
  let θ := complexificationLieEquiv (P).theta
  refine
    { toFun := fun X ↦ ⟨θ X.val, ?_⟩
      map_add' := fun X Y ↦ Subtype.ext (θ.map_add X.val Y.val)
      map_smul' := fun z X ↦ Subtype.ext (θ.map_smul z X.val)
      map_lie' := fun {X Y} ↦ Subtype.ext (θ.map_lie X.val Y.val) }
  have mem (Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
      Y ∈ (G).levi ↔ ⁅H, Y⁆ = 0 := by
    rw [← J.ordinaryGrading_levi]
    rfl
  have hX := (mem X.val).mp X.property
  apply (mem (θ X.val)).mpr
  have h : complexificationLieEquiv (P).theta ⁅H, X.val⁆ =
      ⁅complexificationLieEquiv (P).theta H, θ X.val⁆ := θ.map_lie H X.val
  rw [hX, map_zero, ht, neg_lie] at h
  exact neg_eq_zero.mp h.symm

theorem centralSignCartanOnLevi_involutive :
    Function.Involutive (centralSignCartanOnLevi hs hp η hη hlen hform J) := by
  intro X
  apply Subtype.ext
  apply (centralRealSplitCoordinates s hs).injective
  apply Subtype.ext
  change (centralRealSplitCoordinates s hs
    (complexificationLieEquiv (P).theta (complexificationLieEquiv (P).theta X.val))).val = _
  rw [centralOrdinaryFrame_cartan_matrix hs, centralOrdinaryFrame_cartan_matrix hs,
    Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]
  rfl

/-- The opposite projection is the original projection after Cartan
transport of its parabolic argument. -/
theorem centralSignOppositeProjection_exists
    (X : (centralSignOppositeNormalizedData hs hp η hη hlen hform J).parabolicData.parabolic) :
    ∃ Y : (N).parabolicData.parabolic, Y.val = complexificationLieEquiv (P).theta X.val ∧
      (N).parabolicData.projection Y =
        (centralSignOppositeNormalizedData hs hp η hη hlen hform J).parabolicData.projection X :=
  ⟨originalOrdinaryOppositeEquiv r N H ht hD X,
    (originalOrdinaryOppositeEquiv_val r N H ht hD X).symm, rfl⟩

/-- The genuine opposite-parabolic module with coefficient and parameter
obtained by Cartan transport from the negative ordinary parameter. -/
def centralSignOppositeParabolicRay (ν : Module.Dual ℂ (G).splitSpace) (a v : ℝ) :
    PairModule.{0} (P).algebraicPair :=
  let oppositeParameter := -(ν + (v : ℂ) • centralMovingLineDirection hs hp η hη hlen hform
    (centralSignRayLines hs hp η hη hlen hform ν a))
  ((originalOrdinaryOppositeData r N H ht hD).parameterFunctor
    (originalOrdinaryOppositeParameter r N H ht hD (χ oppositeParameter)) (P).preservesBracket).obj Z

/-- The opposite-parabolic target is isomorphic to the negative-parameter
ordinary module carrying the invariant opposite pairing. -/
def centralSignOppositeParabolicRay_iso
    (ν : Module.Dual ℂ (G).splitSpace) (a v : ℝ) :
    centralSignOppositeOrdinaryRay hs hp η hη hlen hform J Z ν a v ≅
      centralSignOppositeParabolicRay hs hp η hη hlen hform J Z ν a v := by
  let oppositeParameter := -(ν + (v : ℂ) • centralMovingLineDirection hs hp η hη hlen hform
    (centralSignRayLines hs hp η hη hlen hform ν a))
  have hc := originalOrdinaryOppositeData_exists_iso (L := J.leviPair) r N H ht hD
    (χ oppositeParameter) Z (J.data.outerSplit.compact_trivial oppositeParameter)
  let iso := oppositeInductionIso hc
  dsimp only [centralSignOppositeOrdinaryRay, centralSignOppositeParabolicRay,
    OrdinaryInduction.ComparisonData.ordinaryFrom]
  dsimp only [oppositeParameter] at iso
  with_reducible assumption

/-- Transport the supplied normalized long morphism to the target of the
invariant opposite-parameter pairing. -/
def centralSignLongIntertwinerOfOpposite
    (ν : Module.Dual ℂ (G).splitSpace) (a v : ℝ)
    (A : centralSignOrdinaryRay hs hp η hη hlen hform J Z ν a v ⟶
      centralSignOppositeParabolicRay hs hp η hη hlen hform J Z ν a v) :
    CentralSignLongIntertwiner hs hp η hη hlen hform J Z ν a v :=
  A ≫ (centralSignOppositeParabolicRay_iso hs hp η hη hlen hform J Z ν a v).inv

end Planes

section Lines

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r j : ℕ}

local notation "P" => originalSymplecticCartanPair r
local notation "N" => originalZeroFinePrincipalData r
local notation "H" => ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement (zeroPrincipalSplitGrading r))

private theorem zeroSignOrdinaryGrading_theta : complexificationLieEquiv (P).theta H = -H := by
  apply (symplecticComplexification (I := Fin r)).injective
  apply Subtype.ext
  change (symplecticComplexification (complexificationLieEquiv (P).theta H)).val =
    (symplecticComplexification (-H)).val
  rw [symplecticComplexification_theta (P).theta (fun _ ↦ rfl), map_neg]
  change -(symplecticComplexification H).val.transpose = -(symplecticComplexification H).val
  rw [lemma47ComplexSplitElement_matrix, Matrix.diagonal_transpose]

private theorem zeroSignOrdinaryParabolic_eq_nonnegativeAdjoint :
    (N).induction.parabolicData.parabolic = nonnegativeAdjointSubalgebra H :=
  (zeroPrincipal_parabolic_eq_splitFlag r).trans
    (lemma47_nonnegativeAdjoint_eq_splitParabolic (zeroPrincipalSplitGrading r)).symm

local notation "ht" => zeroSignOrdinaryGrading_theta (r := r)
local notation "hD" => zeroSignOrdinaryParabolic_eq_nonnegativeAdjoint (r := r)

/-- Opposite-parabolic target for the line-only ray. -/
def zeroSignOppositeParabolicRay (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (a v : ℝ) : PairModule.{0} (P).algebraicPair :=
  let oppositeParameter := -(ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν a))
  ((originalOrdinaryOppositeData r (N).induction H ht hD).parameterFunctor
    (originalOrdinaryOppositeParameter r (N).induction H ht hD ((N).split.character oppositeParameter))
    (P).preservesBracket).obj (centralSubsetSignModule S.val)

def zeroSignOppositeParabolicRay_iso (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (a v : ℝ) :
    zeroSignOppositeOrdinaryRay S ν a v ≅ zeroSignOppositeParabolicRay S ν a v := by
  let oppositeParameter := -(ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν a))
  have hc := originalOrdinaryOppositeData_exists_iso r (N).induction H ht hD
    ((N).split.character oppositeParameter) (centralSubsetSignModule S.val)
    ((N).split.compact_trivial oppositeParameter)
  let iso := oppositeInductionIso hc
  dsimp only [zeroSignOppositeOrdinaryRay, zeroSignOppositeParabolicRay,
    OrdinaryInduction.ZeroFinePrincipalData.principal]
  dsimp only [oppositeParameter] at iso
  with_reducible assumption

/-- Transport the line-only long morphism to the target of the opposite pairing. -/
def zeroSignLongIntertwinerOfOpposite (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (a v : ℝ)
    (A : zeroSignOrdinaryRay S ν a v ⟶ zeroSignOppositeParabolicRay S ν a v) :
    ZeroSignLongIntertwiner S ν a v := A ≫ (zeroSignOppositeParabolicRay_iso S ν a v).inv

private theorem oppositeSplitDiagonal_character
    (ν₀ : Module.Dual ℂ (Fin r → ℂ)) (U : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
    (-ν₀) (fun i ↦ (symplecticComplexification
      (complexificationLieEquiv (P).theta U)).val (.inl i) (.inl i)) =
      ν₀ (fun i ↦ (symplecticComplexification U).val (.inl i) (.inl i)) := by
  rw [symplecticComplexification_theta (P).theta (fun _ ↦ rfl)]
  change (-ν₀) (-(fun i ↦ (symplecticComplexification U).val (.inl i) (.inl i))) = _
  rw [LinearMap.neg_apply, map_neg, neg_neg]

private theorem oppositeSplitParameter_diagonal
    (ν₀ : Module.Dual ℂ (Fin r → ℂ))
    (X : nonnegativeAdjointSubalgebra (-H)) :
    (originalOrdinaryOppositeParameter r (N).induction H ht hD
      ((N).split.character (-ν₀))).differential X =
      ν₀ (fun i ↦ (symplecticComplexification X.val).val (.inl i) (.inl i)) :=
  (originalOrdinaryOppositeParameter_differential r (N).induction H ht hD
    ((N).split.character (-ν₀)) X).trans (oppositeSplitDiagonal_character ν₀ X.val)

private theorem oppositeFlagComparison
    (b : Fin r → ℝ) (hb : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) b))
    (M : OrdinaryInduction.NormalizedData (P).algebraicPair (zeroSignCartanPair r))
    (χ : PairCharacter M.parabolicData.parabolicPair) (hχ : (χ.value : ZeroSignCoordinateAlgebra r) = 1)
    (Z : PairModule.{0} (zeroSignCartanPair r)) (ν : Module.Dual ℂ (Fin r → ℂ))
    (hF : M.parabolicData.parabolic = lemma47OriginalSplitParabolicLie r b)
    (hr : M.parabolicData.compact.coordinate = zeroSignRestriction r)
    (hπ : M.parabolicData.projection = 0) (hd : ∀ X : M.parabolicData.parabolic,
      χ.differential X = ν (fun i ↦ (symplecticComplexification X.val).val (.inl i) (.inl i))) :
    ∃ E : (M.parameterFunctor χ (P).preservesBracket).obj Z ≅ zeroSignFlagPrincipal b hb Z ν,
      ((zeroSignFlagNormalizedData b).parameterEvaluation (P).preservesBracket
        (zeroSignFlagParameter b hb ν) Z).comp (PairModule.linearMap E.hom) =
          M.parameterEvaluation (P).preservesBracket χ Z :=
  zeroSignFlagPrincipal_exists_iso b hb M χ hχ Z ν hF hr hπ hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The last signed chamber induces the same module as the actual
opposite target. The negative parameter in the Cartan-conjugate
description becomes the original parameter on the fixed split Cartan.
The source is `zeroSignOppositeParabolicRay S ν a v`, displayed using
the same normalized data and character as its evaluation. -/
theorem zeroSignOppositeParabolicRay_exists_flagIso (S : Set.powersetCard (Fin r) j)
    (ν : Module.Dual ℂ (Fin r → ℂ)) (a v : ℝ) :
    let x := zeroPrincipalSplitGrading r
    let hx := zeroPrincipalSplitGrading_signed_injective (r := r)
    let hOpp : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (-x)) := by
      have hn (i : Fin r ⊕ Fin r) : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (-x) i =
          -OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i := by cases i <;> rfl
      intro i j hij
      rw [hn, hn] at hij
      exact hx (neg_injective hij)
    let oppositeParameter := ν + (v : ℂ) • zeroMovingLineDirection (zeroSignRayLines ν a)
    let M := originalOrdinaryOppositeData r (N).induction H ht hD
    let χ := originalOrdinaryOppositeParameter r (N).induction H ht hD ((N).split.character (-oppositeParameter))
    let Z := centralSubsetSignModule S.val
    ∃ E : (M.parameterFunctor χ (P).preservesBracket).obj Z ≅
        zeroSignFlagPrincipal (-x) hOpp Z oppositeParameter,
      ((zeroSignFlagNormalizedData (-x)).parameterEvaluation (P).preservesBracket
        (zeroSignFlagParameter (-x) hOpp oppositeParameter) Z).comp (PairModule.linearMap E.hom) =
          M.parameterEvaluation (P).preservesBracket χ Z := by
  intro x hx hOpp oppositeParameter M χ Z
  have hneg : lemma47OriginalSplitElement (-x) = -lemma47OriginalSplitElement x := by
    apply Subtype.ext
    have hn (i : Fin r ⊕ Fin r) : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (-x) i =
        -OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i := by cases i <;> rfl
    change Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (-x)) =
      -Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) x)
    rw [Matrix.diagonal_neg]
    exact congrArg Matrix.diagonal (funext hn)
  have hF : M.parabolicData.parabolic = lemma47OriginalSplitParabolicLie r (-x) := by
    change nonnegativeAdjointSubalgebra (-H) = _
    rw [← lemma47_nonnegativeAdjoint_eq_splitParabolic (-x), hneg, TensorProduct.tmul_neg]
  have hπ : M.parabolicData.projection = 0 := by
    apply LieHom.ext
    intro X
    exact Subsingleton.elim _ _
  have hiso := oppositeFlagComparison (-x) hOpp M χ rfl Z oppositeParameter hF rfl hπ
    (oppositeSplitParameter_diagonal oppositeParameter)
  with_reducible assumption

end Lines

end ClassicalFPP.SectionFour
