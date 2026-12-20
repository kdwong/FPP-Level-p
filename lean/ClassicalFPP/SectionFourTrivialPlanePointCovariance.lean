import ClassicalFPP.SectionFourTrivialSignedWallPointTransport
import ClassicalFPP.SectionFourTrivialExchangeLieBlock
import ClassicalFPP.SectionFourTrivialEndSymplecticBlock
import ClassicalFPP.SectionFourTrivialPlaneWallLie
import ClassicalFPP.SectionFourTrivialWallPointSeparation

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (e : Fin 3 ⊕ U ≃ Fin n) (y : Fin n → ℝ) (ε : Fin n → Bool)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation:max "B" y:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y)
local notation:max "r" y:arg => lemma47SplitCompactComplexRestriction y
local notation:max "P" y:arg => lemma47SplitLeviPair y
local notation:max "K" y:arg => WithConv ((B y) →ₐ[ℂ] ℂ)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation:max "A" i:arg => e (Sum.inl i)
local notation "z" => (fun i ↦ if ε i then -y i else y i)
local notation "q" => wallSignCompactPoint ε
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points

/-- In the signed exchange frame, the active compact matrix is the
submatrix of the conjugated original point. -/
def planeWallActiveMatrix (p : K y) : Mat :=
  (N (q * BialgHom.mapDomain (r y) p * q⁻¹)).val.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)

/-- A compact point on an exchange wall acts on the active signed
eigenspace by an orthogonal matrix. -/
theorem planeWallActiveMatrix_orthogonal
    (c : ℝ) (hc : c ≠ 0) (hA : ∀ i, z (A i) = c)
    (hU : ∀ i : U, |z (e (.inr i))| ≠ |c|)
    (p : K y) :
    let G := planeWallActiveMatrix e y ε p
    G.transpose * G = 1 := by
  intro G
  obtain ⟨p',hp'⟩ := exists_wallTurnedCompactPoint y ε p
  let M := (lemma47SplitCompactPointsEquiv z p'.ofConv).val
  let active := M.toBlocks₁₁.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  have hM := (lemma47SplitCompactPointsEquiv z p'.ofConv).property.2.2
  change Commute M ((symplecticComplexification
    ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement z)).val.map (algebraMap ℂ ℂ)) at hM
  rw [lemma47ComplexSplitElement_matrix] at hM
  have hS := (commute_realDiagonal_iff_support (w z) M).mp hM
  have hB (i j : Fin 3) : M (.inl (A i)) (.inr (A j)) = 0 := by
    apply hS
    change z (A i) ≠ -z (A j)
    rw [hA,hA]
    intro h
    exact hc (by linarith)
  have hZero (u : Fin n ⊕ Fin n) (i : Fin 3)
      (hu : ∀ j : Fin 3, u ≠ .inl (A j)) : M u (.inl (A i)) = 0 := by
    apply hS
    intro he
    rcases u with u | u
    · obtain ⟨u,rfl⟩ := e.surjective u
      rcases u with j | j
      · exact hu j rfl
      · exact hU j (congrArg abs (he.trans (hA i)))
    · obtain ⟨u,rfl⟩ := e.surjective u
      rcases u with j | j
      · change -z (A j) = z (A i) at he
        rw [hA,hA] at he
        exact hc (by linarith)
      · change -z (e (.inr j)) = z (A i) at he
        exact hU j ((abs_neg _).symm.trans (congrArg abs (he.trans (hA i))))
  have hG : G = active := by
    change (N (q * BialgHom.mapDomain (r y) p * q⁻¹)).val.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = active
    rw [← hp',lemma47NativeCompactPhase_matrix]
    ext i j
    change M (.inl (A i)) (.inl (A j)) + Complex.I * M (.inl (A i)) (.inr (A j)) = _
    rw [hB,mul_zero,add_zero]
    rfl
  rw [hG]
  ext i j
  have hO := congrFun (congrFun (lemma47SplitCompactPointsEquiv z p'.ofConv).property.2.1
    (.inl (A i))) (.inl (A j))
  change (∑ u, M u (.inl (A i)) * M u (.inl (A j))) =
    (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (.inl (A i)) (.inl (A j)) at hO
  have hsum : (∑ u, M u (.inl (A i)) * M u (.inl (A j))) =
      ∑ l : Fin 3, M (.inl (A l)) (.inl (A i)) * M (.inl (A l)) (.inl (A j)) := by
    rw [Fintype.sum_sum_type, ← e.sum_comp (fun u ↦ M (.inl u) (.inl (A i)) * M (.inl u) (.inl (A j))),
      Fintype.sum_sum_type]
    have h1 : (∑ u : U, M (.inl (e (.inr u))) (.inl (A i)) *
        M (.inl (e (.inr u))) (.inl (A j))) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      exact mul_eq_zero.mpr (.inl (hZero _ i (fun j h ↦ Sum.inr_ne_inl
        (e.injective (Sum.inl.inj h)))))
    have h2 : (∑ u : Fin n, M (.inr u) (.inl (A i)) * M (.inr u) (.inl (A j))) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      exact mul_eq_zero.mpr (.inl (hZero _ i (fun _ ↦ Sum.inr_ne_inl)))
    rw [h1,h2,add_zero,add_zero]
  rw [hsum] at hO
  simpa [active, Matrix.toBlocks₁₁, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hO

/-- The adjoint action of the signed wall compact group is conjugation
by the active orthogonal matrix in the plane Lie coordinates. -/
theorem planeWallAdjoint_atPoint
    (c : ℝ) (hc : c ≠ 0) (hA : ∀ i, z (A i) = c)
    (hU : ∀ i : U, |z (e (.inr i))| ≠ |c|)
    (hco : ∀ i j : Fin 3, w y (exchangeSignedAxes ε (.inl (A i))) =
      w y (exchangeSignedAxes ε (.inl (A j))))
    (p : K y) (X : Mat) :
    let j := lemma47PlaneLineWallLie e ε y hco
    let G := planeWallActiveMatrix e y ε p
    atPoint p.ofConv (P y).adjoint (j X) = j (G * X * G.transpose) := by
  intro j G
  obtain ⟨p',hp'⟩ := exists_wallTurnedCompactPoint y ε p
  let Q := MixedCartanCoordinates.complexifyGroup (splitFlagSignChange ε)
  let M := (lemma47SplitCompactPointsEquiv z p'.ofConv).val
  let M₀ := (lemma47SplitCompactPointsEquiv y p.ofConv).val
  let b := endBlockAxes e
  let E := Matrix.reindexAlgEquiv ℂ ℂ b
  have hMatrix (u : Fin n → ℝ) (s : K u) :
      (compactSymplecticDefiningPoints n (BialgHom.mapDomain (r u) s)).val.val =
        (lemma47SplitCompactPointsEquiv u s.ofConv).val := by
    rw [compactSymplecticDefiningPoints_matrix, lemma47SplitCompactPointsEquiv_matrix,
      ← lemma47SplitCompactComplexGenericMatrix_restriction, Matrix.map_map]
    rfl
  have hM : M = Q.val * M₀ * Q⁻¹.val := by
    let D := compactSymplecticDefiningPoints n
    have h : D (BialgHom.mapDomain (r z) p') =
        D q * D (BialgHom.mapDomain (r y) p) * (D q)⁻¹ := by
      calc
        _ = D (q * BialgHom.mapDomain (r y) p * q⁻¹) := congrArg D hp'
        _ = _ := by rw [map_mul, map_mul, map_inv D q]
    have hm := congrArg (fun s : symplecticComplexCompact (I := Fin n) ↦ s.val.val) h
    change (D (BialgHom.mapDomain (r z) p')).val.val =
      (D q).val.val * (D (BialgHom.mapDomain (r y) p)).val.val * (((D q).val)⁻¹).val at hm
    rw [hMatrix, hMatrix, wallSignCompactPoint_matrix] at hm
    exact hm
  have hJ : Commute M (Matrix.J (Fin n) ℂ) :=
    scalarSymplectic_compact_commutes_J M
      (SymplecticGroup.mem_iff'.mp (lemma47SplitCompactPointsEquiv z p'.ofConv).property.1)
      (lemma47SplitCompactPointsEquiv z p'.ofConv).property.2.1
  obtain ⟨h21,h22⟩ := lemma47CompactBlocks_relation M hJ
  have hd := (lemma47SplitCompactPointsEquiv z p'.ofConv).property.2.2
  change Commute M ((symplecticComplexification
    ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement z)).val.map (algebraMap ℂ ℂ)) at hd
  rw [lemma47ComplexSplitElement_matrix] at hd
  have hS := (commute_realDiagonal_iff_support (w z) M).mp hd
  have hpos (i : Fin 3) : w z (b (.inl (.inl i))) = c := hA i
  have hneg (i : Fin 3) : w z (b (.inl (.inr i))) = -c := congrArg Neg.neg (hA i)
  have hout (i : U ⊕ U) : |w z (b (.inr i))| ≠ |c| := by
    rcases i with i | i
    · exact hU i
    · simpa only [show w z (b (.inr (.inr i))) = -z (e (.inr i)) from rfl,abs_neg] using hU i
  have hG : G = M.toBlocks₁₁.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) := by
    change (N (q * BialgHom.mapDomain (r y) p * q⁻¹)).val.submatrix _ _ = _
    rw [← hp',lemma47NativeCompactPhase_matrix]
    ext i k
    have hz : M (b (.inl (.inl i))) (b (.inl (.inr k))) = 0 := by
      apply hS
      rw [hpos,hneg]
      intro h
      exact hc (by linarith)
    change M (.inl (A i)) (.inl (A k)) + Complex.I * M (.inl (A i)) (.inr (A k)) = _
    change M (.inl (A i)) (.inr (A k)) = 0 at hz
    rw [hz,mul_zero,add_zero]
    rfl
  let M₁ := (E.symm M).toBlocks₂₂
  have hB : E.symm M = Matrix.fromBlocks (Matrix.fromBlocks G 0 0 G) 0 0 M₁ := by
    ext (u | u) (v | v)
    · rcases u with u | u <;> rcases v with v | v
      · exact congrFun (congrFun hG u) v |>.symm
      · apply hS; rw [hpos,hneg]; intro h; exact hc (by linarith)
      · apply hS; rw [hpos,hneg]; intro h; exact hc (by linarith)
      · have h := congrFun (congrFun h22 (A u)) (A v)
        exact h.trans (congrFun (congrFun hG u) v).symm
    · apply hS
      intro he
      apply hout v
      rcases u with u | u
      · rw [← he,hpos]
      · rw [← he,hneg,abs_neg]
    · apply hS
      intro he
      apply hout u
      rcases v with v | v
      · rw [he,hpos]
      · rw [he,hneg,abs_neg]
    · rfl
  let Z (Y : Mat) := (endSymplecticBlock e (symplecticLevi Y)).val
  have hZ (Y : Mat) : E.symm (Z Y) =
      Matrix.fromBlocks (symplecticLeviMatrix Y) 0 0 (0 : Matrix (U ⊕ U) (U ⊕ U) ℂ) := by
    change E.symm (E (Matrix.fromBlocks (symplecticLeviMatrix Y) 0 0 0)) = _
    exact E.symm_apply_apply _
  have hact : M * Z X * M.transpose = Z (G * X * G.transpose) := by
    apply E.symm.injective
    have htranspose : E.symm M.transpose = (E.symm M).transpose := by
      ext i k
      rfl
    rw [map_mul, map_mul, htranspose, hB, hZ X, hZ (G * X * G.transpose)]
    simp [symplecticLeviMatrix,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,
      Matrix.transpose_mul,Matrix.mul_assoc]
  have hj (Y : Mat) : (symplecticComplexification (j Y).val).val = Q⁻¹.val * Z Y * Q.val := by
    have heq : (symplecticComplexification (exchangeSymplecticLieBlock e Y)).val = Z Y := by
      rw [exchangeSymplecticLieBlock_matrix]
      ext u v
      obtain ⟨u,rfl⟩ := b.surjective u
      obtain ⟨v,rfl⟩ := b.surjective v
      rcases u with (u | u) | (u | u) <;> rcases v with (v | v) | (v | v)
      all_goals
        simp [Z,b,exchangeBlockMatrix,endBlockAxes,Equiv.sumSumSumComm,Matrix.reindex_apply,
          Matrix.submatrix_apply,symplecticLeviMatrix,symplecticLevi,endSymplecticBlock]
    change (symplecticComplexification (symplecticComplexification.symm
      (exchangeSignChangeLieEquiv ε (symplecticComplexification (exchangeSymplecticLieBlock e Y))))).val = _
    rw [LieEquiv.apply_symm_apply, exchangeSignChangeLieEquiv_matrix, heq]
  have hMInv : M.transpose = Q.val * M₀.transpose * Q⁻¹.val := by
    have hQr : Q.val.transpose = Q⁻¹.val := by
      have hQmem : Q ∈ symplecticComplexCompact (I := Fin n) := by
        change MixedCartanCoordinates.complexifyGroup (splitFlagSignChange ε) ∈ _
        rw [← wallSignCompactPoint_matrix]
        exact (compactSymplecticDefiningPoints n q).property
      have hh := (mem_symplecticComplexCompact_iff Q).mp hQmem
      have hmul : Q.val * Q⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel Q)
      calc
        _ = Q.val.transpose * (Q.val * Q⁻¹.val) := by rw [hmul, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,hh,Matrix.one_mul]
    have hinv : (Q⁻¹).val.transpose = Q.val := by rw [← hQr,Matrix.transpose_transpose]
    rw [hM,Matrix.transpose_mul,Matrix.transpose_mul,hQr,hinv,Matrix.mul_assoc]
  have hQi : Q⁻¹.val * Q.val = 1 := congrArg Subtype.val (inv_mul_cancel Q)
  have hQ : Q.val * Q⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel Q)
  have hphys : M₀ * (Q⁻¹.val * Z X * Q.val) * M₀.transpose =
      Q⁻¹.val * Z (G * X * G.transpose) * Q.val := by
    rw [← hact, hMInv, hM]
    calc
      _ = (Q⁻¹.val * Q.val) * (M₀ * (Q⁻¹.val * Z X * Q.val) * M₀.transpose) *
          (Q⁻¹.val * Q.val) := by rw [hQi,Matrix.one_mul,Matrix.mul_one]
      _ = _ := by noncomm_ring
  apply Subtype.ext
  have hh := atPoint_natural p.ofConv (lemma47OriginalSplitLeviLie n y).incl.toLinearMap
    (lemma47SplitLeviPair_adjoint y) (j X)
  change atPoint p.ofConv (corestrictRationalComodule (r y).toCoalgHom (compactOriginalAdjoint n))
    (j X).val = (atPoint p.ofConv (P y).adjoint (j X)).val at hh
  rw [pairCoordinate_corestrict_atPoint] at hh
  rw [← hh]
  apply symplecticComplexification.injective
  apply Subtype.ext
  let D := compactSymplecticDefiningPoints n
  let k := BialgHom.mapDomain (r y) p
  change (symplecticComplexification (atPoint k.ofConv (compactOriginalAdjoint n) (j X).val)).val =
    (symplecticComplexification (j (G * X * G.transpose)).val).val
  rw [compactOriginalAdjoint_atPoint n k (j X).val, hj X, hj (G * X * G.transpose)]
  have hk : (D k).val.val = M₀ := hMatrix y p
  have horth : M₀.transpose * M₀ = 1 := (lemma47SplitCompactPointsEquiv y p.ofConv).property.2.1
  have hinv : (D k⁻¹).val.val = M₀.transpose := by
    have h := congrArg (fun g : symplecticComplexCompact (I := Fin n) ↦ g.val.val)
      (mul_inv_cancel (D k))
    change (D k).val.val * ((D k)⁻¹).val.val = 1 at h
    rw [hk] at h
    calc
      (D k⁻¹).val.val = ((D k)⁻¹).val.val :=
        congrArg (fun g : symplecticComplexCompact (I := Fin n) ↦ g.val.val) (map_inv D k)
      _ = (M₀.transpose * M₀) * ((D k)⁻¹).val.val := by rw [horth, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  change (D k).val.val * (Q⁻¹.val * Z X * Q.val) * (D k⁻¹).val.val =
    Q⁻¹.val * Z (G * X * G.transpose) * Q.val
  rw [hk, hinv]
  exact hphys

/-- Orthogonal conjugation preserves the trace-free symmetric
direction. -/
def planeOrthogonalCongruence (G : Mat) (hG : G.transpose * G = 1) :
    symmetricTracefree →ₗ[ℂ] symmetricTracefree where
  toFun X := ⟨G * X.val * G.transpose, by
    refine ⟨?_,?_⟩
    · change (G * X.val * G.transpose).transpose = G * X.val * G.transpose
      rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
        X.property.1, Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hG,Matrix.one_mul]
      exact X.property.2⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add,Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp [Matrix.mul_smul,Matrix.smul_mul])

/-- The trace-free symmetric direction in the plane exchange is a
rational compact subrepresentation of the actual wall adjoint
module. -/
theorem exists_planeWall_symmetricCoaction
    (c : ℝ) (hc : c ≠ 0) (hA : ∀ i, z (A i) = c)
    (hU : ∀ i : U, |z (e (.inr i))| ≠ |c|)
    (hco : ∀ i j : Fin 3, w y (exchangeSignedAxes ε (.inl (A i))) =
      w y (exchangeSignedAxes ε (.inl (A j)))) :
    ∃ d : TauCeti.Comodule ℂ (B y) symmetricTracefree,
      (∀ (p : K y) X, atPoint p.ofConv d X = planeOrthogonalCongruence (planeWallActiveMatrix e y ε p)
        (planeWallActiveMatrix_orthogonal e y ε c hc hA hU p) X) ∧
      ∀ (X : compactLie) (D : AlgebraicGroupLieAlgebra ℂ (B y)),
        (P y).inclusion D = lemma47PlaneLineWallLie e ε y hco X.val →
        ∀ Y : symmetricTracefree, (letI := d; lieAction symmetricTracefree D Y) = ⁅X,Y⁆ := by
  let j := lemma47PlaneLineWallLie e ε y hco
  let f : symmetricTracefree →ₗ[ℂ] lemma47OriginalSplitLeviLie n y :=
    j.toLinearMap.comp symmetricTracefree.subtype
  have hf : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    ext i k
    have h' := congrArg (fun Z : lemma47OriginalSplitLeviLie n y ↦
      (symplecticComplexification Z.val).val
        (exchangeSignedAxes ε (.inl (A i))) (exchangeSignedAxes ε (.inl (A k)))) h
    change (symplecticComplexification (signedExchangeSymplecticLieBlock e ε X.val)).val
        (exchangeSignedAxes ε (.inl (A i))) (exchangeSignedAxes ε (.inl (A k))) =
      (symplecticComplexification (signedExchangeSymplecticLieBlock e ε Y.val)).val
        (exchangeSignedAxes ε (.inl (A i))) (exchangeSignedAxes ε (.inl (A k))) at h'
    rw [signedExchangeSymplecticLieBlock_entry, signedExchangeSymplecticLieBlock_entry] at h'
    have h₁ : exchangeAxisSign ε (.inl (A i)) ≠ 0 := by
      cases he : ε (A i) <;> simp [exchangeAxisSign,he]
    have h₂ : exchangeAxisSign ε (.inl (A k)) ≠ 0 := by
      cases he : ε (A k) <;> simp [exchangeAxisSign,he]
    have hentry (T : Mat) :
        symplecticLeviMatrix (exchangeBlockMatrix e T) (.inl (A i)) (.inl (A k)) = T i k := by
      change (Matrix.fromBlocks T 0 0 (0 : Matrix U U ℂ))
        (e.symm (e (.inl i))) (e.symm (e (.inl k))) = T i k
      simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]
    rw [hentry X.val, hentry Y.val] at h'
    exact mul_left_cancel₀ (mul_ne_zero h₁ h₂) h'
  let action (p : K y) := planeOrthogonalCongruence (planeWallActiveMatrix e y ε p)
    (planeWallActiveMatrix_orthogonal e y ε c hc hA hU p)
  have hcov (p : K y) (X : symmetricTracefree) :
      atPoint p.ofConv (P y).adjoint (f X) = f (action p X) :=
    planeWallAdjoint_atPoint e y ε c hc hA hU hco p X.val
  letI : TauCeti.Comodule ℂ (B y) (lemma47OriginalSplitLeviLie n y) := (P y).adjoint
  let W := subcomoduleOfAlgebraicPoints (lemma47WallCompactAlgebraicPointsSeparate y)
    (P y).adjoint f.range (fun p vector hz ↦ by
      obtain ⟨X,rfl⟩ := hz
      exact ⟨action (toConv p) X, (hcov (toConv p) X).symm⟩)
  let F : symmetricTracefree ≃ₗ[ℂ] W := LinearEquiv.ofInjective f hf
  let d : TauCeti.Comodule ℂ (B y) symmetricTracefree := transport W.instComodule F
  letI := W.instComodule
  letI := d
  have hcol : (f.rTensor (B y)).comp d.coact = (P y).adjoint.coact.comp f :=
    (W.subtype.comp (transportHom W.instComodule F)).map_coact
  refine ⟨d, ?_, ?_⟩
  · intro p X
    apply hf
    exact (atPoint_natural p.ofConv f hcol X).symm.trans (hcov p X)
  · intro X D hD Y
    let J : TauCeti.Comodule.Hom ℂ (B y) symmetricTracefree (lemma47OriginalSplitLeviLie n y) :=
      ⟨f,hcol⟩
    letI : TauCeti.Comodule ℂ (B y) (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
      (lemma47SplitAmbientPair y).adjoint
    let U : TauCeti.Comodule.Hom ℂ (B y) (lemma47OriginalSplitLeviLie n y)
        (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
      ⟨(lemma47OriginalSplitLeviLie n y).incl.toLinearMap,lemma47SplitLeviPair_adjoint y⟩
    apply hf
    apply Subtype.val_injective
    have hn := congrArg (fun tangent : lemma47OriginalSplitLeviLie n y ↦ tangent.val)
      (differential_natural D J Y).symm
    have hn' := (differential_natural D U (f Y)).symm
    have h := (LinearMap.congr_fun ((lemma47SplitAdjointModule y).differential D)
      ((f Y).val)).symm
    change _ = ⁅((P y).inclusion D).val,(j Y.val).val⁆ at h
    refine hn.trans (hn'.trans (h.trans ?_))
    rw [hD]
    exact (((lemma47OriginalSplitLeviLie n y).incl.comp j).map_lie X.val Y.val).symm

theorem plane_cartanH_exchangeBlockMatrix :
    exchangeBlockMatrix e cartanH.val =
      (2 * Complex.I) • (Matrix.single (e (.inl 1)) (e (.inl 0)) 1 -
        Matrix.single (e (.inl 0)) (e (.inl 1)) 1) := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rcases i with i | i <;> rcases j with j | j
  all_goals simp [exchangeBlockMatrix,cartanH,compactRotation,rotation,
    Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.single_apply,Matrix.smul_apply,
    e.injective.eq_iff,smul_eq_mul]
  all_goals ring

end ClassicalFPP.SectionFour.RealPlane
