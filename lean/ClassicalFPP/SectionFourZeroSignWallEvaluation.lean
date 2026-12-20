import ClassicalFPP.SectionFourZeroSignWallCircle
import ClassicalFPP.SectionFourSignAlgebraicRankOne
import ClassicalFPP.FullTangentRationalPairModule
import ClassicalFPP.PairCoordinateAdjointTransport

/-! Compact weights and reciprocity on a minimal wall. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- Compact reciprocity for a complementary full tangent subpair. -/
private theorem fullTangentCompactEvaluation_bijective
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : AlgebraicPair A g} {L : AlgebraicPair B l} (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : PairModule.{0} L)
    (Q : AlgebraicPair A P.inclusion.range)
    (hinc : P.inclusion.range.incl.comp Q.inclusion = P.inclusion)
    (had : (P.inclusion.range.incl.toLinearMap.rTensor A).comp Q.adjoint.coact =
      P.adjoint.coact.comp P.inclusion.range.incl.toLinearMap)
    (hder : letI := P.adjoint; ∀ (t : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      coactComponent (tangentFunctional A t) x = ⁅P.inclusion t, x⁆)
    (hconj : ∀ (p : WithConv (A →ₐ[ℂ] ℂ)) (t : AlgebraicGroupLieAlgebra ℂ A),
      atPoint p.ofConv P.adjoint (P.inclusion t) = P.inclusion (conjugateTangent p t))
    (hfull : Function.Bijective Q.inclusion) (hA : AlgebraicPointsSeparate A)
    (ht : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ ∧
      Disjoint N.parabolicData.parabolic.toSubmodule P.inclusion.range.toSubmodule)
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ A V) :
    Function.Bijective (N.parameterEvaluationCompactHom hP χ Z d) := by
  let W := Q.fullTangentRationalModule hfull hA
    (AlgebraicPair.subpair_inclusion_conjugateTangent (P := P) (Q := Q)
      P.inclusion.range.incl Subtype.val_injective hinc had hconj) d
  have hs := N.parameterEvaluationCompactHom_surjective_of_tangent_intersection
    hP χ Z P.inclusion.range Q W hinc had hder ht.1 (fun x hx ↦ ⟨0, by
      rw [map_zero]
      exact Subtype.ext (Submodule.disjoint_def.mp ht.2 x.val x.property hx).symm⟩)
  exact ⟨N.parameterEvaluationCompactHom_injective hP χ Z ht.1 d, hs⟩

variable {n : ℕ} (a c : Fin n → ℝ)

local notation "P" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ZeroSignCoordinateAlgebra n
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
local notation "T" => zeroSignCartanPair n
local notation "D" => lemma47OriginalSplitParabolicLie n a
local notation "D'" => lemma47OriginalSplitParabolicLie n c
local notation "L" => lemma47OriginalSplitLeviLie n c
local notation "Q" => lemma47SplitLeviPair c
local notation "S" => (D).comap (L).incl
local notation "r" => lemma47SplitCompactComplexRestriction c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free
private local instance : Module.Free ℂ C := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ C := Module.Flat.of_free

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)
variable (ha : Function.Injective (w a))

local notation "N" => zeroSignFlagNormalizedData a
local notation "O" => lemma47SplitNormalizedData c
local notation "M" => zeroSignStageNormalizedData c f hf (D) (zeroSignFlag_stable a)

local notation "Idx" => Fin n ⊕ Fin n

section Nested

variable (h : ∀ i j : Fin n ⊕ Fin n, w c i < w c j → w a i < w a j)

include ha in
private theorem regularFlag_compact_matrix_zero (X : LieAlgebra.Symplectic.sp (Fin n) ℂ)
    (hp : X ∈ lemma47SplitParabolicMatrixLie («S» := ℂ) a)
    (hk : -X.val.transpose = X.val) : X = 0 := by
  have hskew := neg_eq_iff_eq_neg.mp hk
  have hl := lemma47_parabolic_inf_compact_le_levi a
    (show X ∈ lemma47SplitParabolicMatrixLie («S» := ℂ) a ⊓ lemma47CompactMatrixLie from
      ⟨hp, (mem_lemma47CompactMatrixLie X).mpr hskew⟩)
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change X.val i j = 0
  by_cases hij : i = j
  · subst j
    have hh : X.val i i = -X.val i i := congrArg (fun Y : Matrix Idx Idx ℂ ↦ Y i i) hskew
    exact CharZero.eq_neg_self_iff.mp hh
  · exact (mem_lemma47SplitLeviMatrixLie a X).mp hl i j (ha.ne hij)

include ha in
private theorem regularFlag_compact_tangent_zero (t : AlgebraicGroupLieAlgebra ℂ A)
    (hp : (P).inclusion t ∈ D) : (P).inclusion t = 0 := by
  let e := symplecticComplexification (I := Fin n)
  have he : e ((P).inclusion t) = compactDefiningSymplecticLieHom n t := e.apply_symm_apply _
  have hk := (compactDefiningSymplecticLieHom_mem_range_iff n (e ((P).inclusion t))).mp ⟨t, he.symm⟩
  exact e.injective
    ((regularFlag_compact_matrix_zero a ha (e ((P).inclusion t)) hp hk).trans (map_zero e).symm)

include ha h in
/-- In the wall Levi the inner minimal parabolic and the compact
tangent span, and their intersection is zero. -/
theorem zeroSignFlagStage_compact_tangent_decomposition :
    (S).toSubmodule ⊔ (Q).inclusion.range.toSubmodule = ⊤ ∧
      Disjoint (S).toSubmodule (Q).inclusion.range.toSubmodule := by
  refine ⟨zeroSignStage_tangent_span c D (fun _ hx ↦ lemma47SplitParabolic_le_of_signed_order a c h hx)
    (lemma47_original_parabolic_compact_tangent_span n a), ?_⟩
  apply Submodule.disjoint_def.mpr
  rintro X hX ⟨t, ht⟩
  have he : (P).inclusion (coordinateTangentMap r t) = X.val := congrArg Subtype.val ht
  have hp : (P).inclusion (coordinateTangentMap r t) ∈ D :=
    Eq.mpr (congrArg (fun y ↦ y ∈ D) he) hX
  exact Subtype.ext (he.symm.trans (regularFlag_compact_tangent_zero a ha _ hp))

include h in
/-- Compact reciprocity is injective for the actual wall induction. -/
theorem zeroSignFlagStage_parameterEvaluationCompactHom_injective
    (ν : Module.Dual ℂ (Fin n → ℂ)) (Z : PairModule.{0} T)
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ C V) :
    Function.Injective ((M).parameterEvaluationCompactHom
      (zeroPrincipalStage_levi_preservesBracket c) (zeroSignFlagStageInnerCharacter a c f hf ha ν) Z d) :=
  (M).parameterEvaluationCompactHom_injective _ _ Z
    (zeroSignFlagStage_compact_tangent_decomposition a c ha h).1 d

local notation "kQ" => (Q).inclusion.range

private theorem zeroSignFlagWallLevi_adjoint_differential :
    letI := (Q).adjoint
    ∀ (t : AlgebraicGroupLieAlgebra ℂ C) (X : L),
      coactComponent (tangentFunctional C t) X = ⁅(Q).inclusion t, X⁆ :=
  AlgebraicPair.subpair_adjoint_differential
    («P» := lemma47SplitAmbientPair c) («Q» := Q) (L).incl Subtype.val_injective
    (lemma47SplitLeviPair_inclusion c) (lemma47SplitLeviPair_adjoint c)
    (fun d Y ↦ (LinearMap.congr_fun ((lemma47SplitAdjointModule c).differential d) Y).symm)

private theorem zeroSignFlagWallLevi_inclusion_conjugate
    (p : WithConv (C →ₐ[ℂ] ℂ)) (tangent : AlgebraicGroupLieAlgebra ℂ C) :
    atPoint p.ofConv (Q).adjoint ((Q).inclusion tangent) = (Q).inclusion (conjugateTangent p tangent) :=
  AlgebraicPair.subpair_inclusion_conjugateTangent
    («P» := lemma47SplitAmbientPair c) («Q» := Q) (L).incl Subtype.val_injective
    (lemma47SplitLeviPair_inclusion c) (lemma47SplitLeviPair_adjoint c)
    ((lemma47SplitAmbientPair c).inclusion_conjugateTangent (lemma47SplitAmbient_preservesBracket c)
      (fun d Y ↦ (LinearMap.congr_fun ((lemma47SplitAdjointModule c).differential d) Y).symm)
      (LieAlgebra.center_eq_bot (R := ℂ) («L» := ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ))) p tangent

private def zeroSignFlagWallCompactSubcomodule (hC : AlgebraicPointsSeparate C) :
    letI := (Q).adjoint
    TauCeti.Subcomodule ℂ C L :=
  subcomoduleOfAlgebraicPoints hC (Q).adjoint (kQ).toSubmodule (by
    rintro p _ ⟨tangent, rfl⟩
    exact ⟨conjugateTangent (WithConv.toConv p) tangent,
      (zeroSignFlagWallLevi_inclusion_conjugate c (WithConv.toConv p) tangent).symm⟩)

private def zeroSignFlagWallCompactPair (hC : AlgebraicPointsSeparate C) : AlgebraicPair C kQ where
  inclusion := (Q).inclusion.rangeRestrict
  adjoint :=
    letI := (Q).adjoint
    (zeroSignFlagWallCompactSubcomodule c hC).instComodule

private theorem zeroSignFlagWallCompactPair_adjoint (hC : AlgebraicPointsSeparate C) :
    ((kQ).incl.toLinearMap.rTensor C).comp (zeroSignFlagWallCompactPair c hC).adjoint.coact =
      (Q).adjoint.coact.comp (kQ).incl.toLinearMap :=
  letI := (Q).adjoint
  (TauCeti.Subcomodule.subtype (zeroSignFlagWallCompactSubcomodule c hC)).map_coact

include h in
/-- Ordinary compact Frobenius reciprocity at the wall. The compact
representation can be arbitrary, and evaluation retains the characters
on the full inducing sign subgroup. -/
theorem zeroSignFlagStage_parameterEvaluationCompactHom_bijective
    (hC : AlgebraicPointsSeparate C)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (Z : PairModule.{0} T)
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ C V) :
    Function.Bijective ((M).parameterEvaluationCompactHom
      (zeroPrincipalStage_levi_preservesBracket c) (zeroSignFlagStageInnerCharacter a c f hf ha ν) Z d) := by
  let compactPair := zeroSignFlagWallCompactPair c hC
  have hinc : (kQ).incl.comp compactPair.inclusion = (Q).inclusion := rfl
  have had : ((kQ).incl.toLinearMap.rTensor C).comp compactPair.adjoint.coact =
      (Q).adjoint.coact.comp (kQ).incl.toLinearMap :=
    zeroSignFlagWallCompactPair_adjoint c hC
  have hi : Function.Injective compactPair.inclusion := by
    intro tangent₁ tangent₂ h
    apply coordinateTangentMap_injective_of_surjective r (lemma47SplitCompactComplexRestriction_surjective c)
    apply (P).injective_inclusion
    exact congrArg (fun X : kQ ↦ X.val.val) h
  have hbij := fullTangentCompactEvaluation_bijective (M)
    (zeroPrincipalStage_levi_preservesBracket c) (zeroSignFlagStageInnerCharacter a c f hf ha ν) Z
    compactPair hinc had (zeroSignFlagWallLevi_adjoint_differential c)
    (zeroSignFlagWallLevi_inclusion_conjugate c) ⟨hi, (Q).inclusion.surjective_rangeRestrict⟩ hC
    (zeroSignFlagStage_compact_tangent_decomposition a c ha h) d
  exact hbij

include h in
/-- Varying the continuous parameter in the inner algebraic induction
preserves its complete compact restriction and inducing evaluation. -/
theorem zeroSignFlagStage_exists_compactEquiv
    (hC : AlgebraicPointsSeparate C)
    (ν ν' : Module.Dual ℂ (Fin n → ℂ)) (Z : PairModule.{0} T) :
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let ξ' := zeroSignFlagStageInnerCharacter a c f hf ha ν'
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    let X' := ((M).parameterFunctor ξ' hQ).obj Z
    letI := X.coaction
    letI := X'.coaction
    ∃ d : TauCeti.Comodule.Hom ℂ C X.V X'.V, Function.Bijective d ∧
      ∀ u, (M).parameterEvaluation hQ ξ' Z (d u) = (M).parameterEvaluation hQ ξ Z u := by
  intro ξ ξ' hQ X X'
  have he := (M).exists_parameterCompactEquiv_of_fixed_fibre hQ ξ Z ξ' rfl rfl
    (fun _ _ _ d ↦ zeroSignFlagStage_parameterEvaluationCompactHom_bijective a c f hf ha h hC ν Z d)
    (fun _ _ _ d ↦ zeroSignFlagStage_parameterEvaluationCompactHom_bijective a c f hf ha h hC ν' Z d)
  exact he

include h in
/-- If the compact wall group is the product of the inducing sign
subgroup and the active circle, evaluation is injective on each circle
weight space. The statement uses only the algebraic compact action. -/
theorem zeroSignFlagStage_evaluation_injective_on_circleWeight
    (hC : AlgebraicPointsSeparate C)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (Z : PairModule.{0} T)
    (T₁ : ℂˣ →* WithConv (C →ₐ[ℂ] ℂ))
    (hcover : ∀ k : WithConv (C →ₐ[ℂ] ℂ), ∃ (u : B →ₐ[ℂ] ℂ) (z : ℂˣ),
      k = WithConv.toConv (u.comp f.toAlgHom) * T₁ z)
    (χ : ℂˣ → ℂ) :
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    Set.InjOn ((M).parameterEvaluation hQ ξ Z)
      {x : X.V | ∀ z : ℂˣ, atPoint (T₁ z).ofConv X.coaction x = χ z • x} := by
  intro ξ hQ X
  have hi := (M).parameterEvaluation_circleWeight_injective_of_compact_factorization
    hQ ξ Z rfl hC (zeroSignFlagStage_compact_tangent_decomposition a c ha h).1
    T₁ hcover χ
  exact hi

include h in
/-- On the actual active circle, ordinary inducing evaluation is
injective on each weight space. If the order-two eigenvalue disagrees
with the inducing sign parity, that weight space is zero. -/
theorem zeroSignFlagStage_circleWeight_evaluation {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (ν : Module.Dual ℂ (Fin n → ℂ)) (U : Finset (Fin n)) (χ : ℂˣ → ℂ) :
    let Z := centralSubsetSignModule U
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    let T₁ := zeroSignWallCircleHom c hc (fun h ↦ (ne_of_lt hpq) (congrArg (w a) h))
    let W : Set X.V := {x | ∀ z : ℂˣ, atPoint (T₁ z).ofConv X.coaction x = χ z • x}
    Set.InjOn ((M).parameterEvaluation hQ ξ Z) W ∧
      (χ (-1) ≠ (-1 : ℂ) ^ zeroSignWallParity U p q → ∀ x ∈ W, x = 0) := by
  intro Z ξ hQ X T₁ W
  have hne : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
  have hcover (k : WithConv (C →ₐ[ℂ] ℂ)) : ∃ (b : B →ₐ[ℂ] ℂ) (z : ℂˣ),
      k = WithConv.toConv (b.comp f.toAlgHom) * T₁ z := by
    obtain ⟨signAxes, z, h⟩ := zeroSignWallCompactPoint_sign_mul_circle a c f hf ha hpq hc hs k
    exact ⟨zeroSignPointOfSubset signAxes, z, h⟩
  have hi := zeroSignFlagStage_evaluation_injective_on_circleWeight a c f hf ha h
    (zeroSignWallCompactAlgebraicPointsSeparate hne hc hs) ν Z T₁ hcover χ
  refine ⟨hi, fun hχ x hx ↦ ?_⟩
  exact (M).parameterEvaluation_circleWeight_eq_zero_of_parity hQ ξ Z rfl T₁ χ hi
    (zeroSignPointOfSubset (zeroSignWallActiveAxes p q)) (zeroSignWallCirclePoint_neg_one c f hf hc hne)
    ((-1 : ℂ) ^ zeroSignWallParity U p q) (zeroSignWallParity_evaluation U p q) hχ x hx

include h in
/-- The incoming inducing evaluation detects the image of a weight
vector of a restricted compact type. Images in the opposite parity
vanish on the actual inner ordinary induction. -/
theorem zeroSignFlagStage_compactMap_circleWeight {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (ν : Module.Dual ℂ (Fin n → ℂ)) (U : Finset (Fin n))
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ C V)
    (k : ℤ) (v : V)
    (hv : ∀ z : ℂˣ,
      atPoint (zeroSignWallCirclePoint c hc (fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)) z) d v =
        ((z : ℂ) ^ k) • v) :
    let Z := centralSubsetSignModule U
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    letI := d
    letI := X.coaction
    ∀ F : TauCeti.Comodule.Hom ℂ C V X.V,
      (((M).parameterEvaluation hQ ξ Z (F v) = 0) → F v = 0) ∧
        (k % 2 ≠ (zeroSignWallParity U p q : ℤ) → F v = 0) := by
  intro Z ξ hQ X F
  letI := d
  letI := X.coaction
  have h := zeroSignFlagStage_circleWeight_evaluation a c f hf ha h hpq hc hs ν U
    (fun z : ℂˣ ↦ (z : ℂ) ^ k)
  have hF (z : ℂˣ) :
      atPoint (zeroSignWallCirclePoint c hc (fun he ↦ (ne_of_lt hpq) (congrArg (w a) he)) z)
        X.coaction (F v) = ((z : ℂ) ^ k) • F v := by
    exact (atPoint_natural (zeroSignWallCirclePoint c hc
      (fun he ↦ (ne_of_lt hpq) (congrArg (w a) he)) z)
      (c := d) (d := X.coaction) F.toLinearMap F.map_coact v).trans
      ((congrArg F.toLinearMap (hv z)).trans (map_smul F.toLinearMap _ v))
  constructor
  · intro he
    exact h.1 hF (by intro z; rw [map_zero, smul_zero]) (by simpa only [map_zero] using he)
  · intro hp
    refine h.2 ?_ (F v) hF
    simpa only [Units.val_neg, Units.val_one] using zeroSignWallParity_zpow_ne U p q k hp

include h in
/-- Compact reciprocity lifts a prescribed sign-compatible coefficient
map, preserving its value on a compact weight vector. -/
theorem zeroSignFlagStage_lift_compactWeight
    (hC : AlgebraicPointsSeparate C)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (Z : PairModule.{0} T)
    {V : Type} [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ C V)
    (T₁ : Subgroup (WithConv (C →ₐ[ℂ] ℂ))) (χ : T₁ → ℂ)
    (v : V) (hv : ∀ z : T₁, atPoint z.val.ofConv d v = χ z • v) :
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    letI := d
    letI : TauCeti.Comodule ℂ B V := Corestrict f.toCoalgHom
    letI := Z.coaction
    ∀ φ : TauCeti.Comodule.Hom ℂ B V Z.V,
      ∃ u : X.V, (∀ z : T₁, atPoint z.val.ofConv X.coaction u = χ z • u) ∧
        (M).parameterEvaluation hQ ξ Z u = φ v := by
  intro ξ hQ X φ
  letI := d
  letI := X.coaction
  letI : TauCeti.Comodule ℂ B V := Corestrict f.toCoalgHom
  letI := Z.coaction
  have hF := (M).parameterEvaluationFixedFibre_bijective hQ ξ Z d rfl
    (zeroSignFlagStage_parameterEvaluationCompactHom_bijective a c f hf ha h hC ν Z d)
  obtain ⟨j, hj⟩ := hF.surjective φ
  have hjv := DFunLike.congr_fun hj v
  have hv' (z : T₁) := (atPoint_natural z.val.ofConv (c := d) (d := X.coaction)
    j.toLinearMap j.map_coact v).trans
      ((congrArg j.toLinearMap (hv z)).trans (map_smul j.toLinearMap _ v))
  have he := (M).parameterEvaluationFixedFibre_apply hQ ξ Z d rfl j v
  exact ⟨_, hv', he.symm.trans hjv⟩


end Nested

end ClassicalFPP.SectionFour
