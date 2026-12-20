import ClassicalFPP.OrdinaryInductionKernelTrace
import ClassicalFPP.SectionFourZeroPrincipalStages
import ClassicalFPP.SectionFourStagedEvaluation
import ClassicalFPP.SectionFourLemma47AssociatedParabolics
import ClassicalFPP.SectionFourLemma47Reciprocity

/-! Algebraic induction in stages for nested real split flags. The fine
Levi may contain discrete planes. -/

noncomputable section

open CategoryTheory LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (d c : Fin n → ℝ)

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
local notation "Lf" => lemma47OriginalSplitLeviLie n d
local notation "Lc" => lemma47OriginalSplitLeviLie n c
local notation "Df" => lemma47OriginalSplitParabolicLie n d
local notation "Dc" => lemma47OriginalSplitParabolicLie n c
local notation "Kf" => lemma47SplitLeviPair d
local notation "Kc" => lemma47SplitLeviPair c
local notation "rf" => lemma47SplitCompactComplexRestriction d
local notation "rc" => lemma47SplitCompactComplexRestriction c
local notation "πf" => lemma47OriginalSplitLeviProjection n d
local notation "πc" => lemma47OriginalSplitLeviProjection n c
local notation "ϕ" => symplecticComplexification (I := Fin n)

private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free
private local instance : Module.Free ℂ C := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ C := Module.Flat.of_free

/-- Continuous twists on an arbitrary split flag have the same
ordinary compact fibre, with the identification specified by evaluation. -/
theorem splitFlag_compactEquiv (Z : PairModule.{0} Kf)
    (χ χ' : PairCharacter (lemma47SplitNormalizedData d).parabolicData.parabolicPair)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1) :
    let P := originalSymplecticCartanPair n
    let N := lemma47SplitNormalizedData d
    let X := (N.parameterFunctor χ P.preservesBracket).obj Z
    let X' := (N.parameterFunctor χ' P.preservesBracket).obj Z
    letI := X.coaction
    letI := X'.coaction
    ∃ j : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) X.V X'.V,
      Function.Bijective j ∧ ∀ x,
        N.parameterEvaluation P.preservesBracket χ' Z (j x) = N.parameterEvaluation P.preservesBracket χ Z x := by
  exact (lemma47SplitNormalizedData d).exists_parameterCompactEquiv_of_fixed_fibre
    (originalSymplecticCartanPair n).preservesBracket χ Z χ' hχ hχ'
    (fun _ _ _ v ↦ lemma47SplitParameterEvaluation_bijective d χ Z v)
    (fun _ _ _ v ↦ lemma47SplitParameterEvaluation_bijective d χ' Z v)

/-- The fine parabolic restricted to the coarse Levi. -/
abbrev splitStageParabolic := (Df).comap (Lc).incl

local notation "S" => splitStageParabolic d c

/-- The map from the relative parabolic to the fine parabolic is the
inclusion on ambient matrices. -/
def splitStageToFine : S →ₗ⁅ℂ⁆ Df where
  toFun X := ⟨X.val.val, X.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

variable (h : ∀ i j : Fin n ⊕ Fin n, w c i < w c j → w d i < w d j)

include h in
theorem splitStage_fine_le_coarse : Df ≤ Dc :=
  fun _ hx ↦ lemma47SplitParabolic_le_of_signed_order d c h hx

def splitStageInclusion : Df →ₗ⁅ℂ⁆ Dc :=
  LieSubalgebra.inclusion (splitStage_fine_le_coarse d c h)

include h in
theorem splitStage_coarseProjection_mem (Y : Dc) :
    (πc Y).val ∈ Df ↔ Y.val ∈ Df := by
  obtain ⟨_, _, hmem, _⟩ := lemma47OriginalSplitLeviProjection_stages n d c h
  exact hmem Y

/-- The coarse projection takes the fine parabolic into the relative
parabolic. -/
def splitStageProjection : Df →ₗ⁅ℂ⁆ S := by
  let p := (πc).comp (splitStageInclusion d c h)
  have hp (X : Df) : p X ∈ S :=
    (splitStage_coarseProjection_mem d c h (splitStageInclusion d c h X)).mpr X.property
  exact
    { toLinearMap := p.toLinearMap.codRestrict (S).toSubmodule hp
      map_lie' := fun {X Y} ↦ Subtype.ext (p.map_lie X Y) }

theorem splitStage_projection_comp (X : Df) :
    πf (splitStageToFine d c (splitStageProjection d c h X)) = πf X := by
  obtain ⟨i, hi, _, hproj⟩ := lemma47OriginalSplitLeviProjection_stages n d c h
  obtain ⟨_, hx⟩ := hproj X
  cases hi
  exact hx

theorem splitStage_contains_coarse_radical (Y : Dc) (hY : πc Y = 0) :
    ∃ X : Df, splitStageInclusion d c h X = Y := by
  have hy := (splitStage_coarseProjection_mem d c h Y).mp (by rw [hY]; exact (Df).zero_mem)
  exact ⟨⟨Y.val, hy⟩, Subtype.ext rfl⟩

include h in
/-- Fine compact matrices preserve every coarse block, so the compact
restriction factors through the actual coarse stabilizer. -/
theorem exists_splitStageCompactRestriction : ∃ f : C →ₐc[ℂ] B, f.comp rc = rf := by
  apply exists_lemma47SplitCompactRestriction_of_refinement d c
  intro i j hij
  apply le_antisymm
  · exact le_of_not_gt (fun hji ↦ (ne_of_gt (h j i hji)) hij)
  · exact le_of_not_gt (fun hij' ↦ (ne_of_lt (h i j hij')) hij)

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
  (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d))

local notation "Q" => coordinateRestrictedPair Kc f
local notation "P" => lemma47SplitAmbientPair d

include hf in
theorem splitStage_ambient_adjoint :
    ((Lc).incl.toLinearMap.rTensor B).comp (Q).adjoint.coact =
      (P).adjoint.coact.comp (Lc).incl.toLinearMap := by
  let _ := (Kc).adjoint
  let _ := (lemma47SplitAmbientPair c).adjoint
  let _ := corestrictRationalComodule f.toCoalgHom (Kc).adjoint
  let _ := corestrictRationalComodule f.toCoalgHom (lemma47SplitAmbientPair c).adjoint
  let i : Hom ℂ C Lc g := ⟨(Lc).incl.toLinearMap, lemma47SplitLeviPair_adjoint c⟩
  have hi := (corestrictHom («C» := C) (D := B) (M := Lc) (N := g) f.toCoalgHom i).map_coact
  have he : corestrictRationalComodule f.toCoalgHom (lemma47SplitAmbientPair c).adjoint = (P).adjoint := by
    change corestrictRationalComodule f.toCoalgHom
      (corestrictRationalComodule (rc).toCoalgHom (originalSymplecticCartanPair n).adjoint) = _
    rw [corestrictRationalComodule_comp, hf]
    rfl
  rw [← he]
  exact hi

include hf in
private theorem splitStage_inclusion_tangent (D : AlgebraicGroupLieAlgebra ℂ B) :
    ((Q).inclusion D).val = (P).inclusion D := by
  have hD : coordinateTangentMap rc (coordinateTangentMap f D) = coordinateTangentMap rf D :=
    (LieHom.congr_fun (coordinateTangentMap_comp rc f) D).symm.trans
      (congrArg (fun k : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] B ↦
        coordinateTangentMap k D) hf)
  exact congrArg (originalSymplecticCartanPair n).inclusion hD

include hf in
private theorem splitStageSubmodule_stable (p : B →ₐ[ℂ] ℂ) (X : Lc)
    (hX : X ∈ S) : atPoint p (Q).adjoint X ∈ S := by
  let Xf : Df := ⟨X.val, hX⟩
  have he := (atPoint_natural p (Lc).incl.toLinearMap
    (splitStage_ambient_adjoint d c f hf) X).symm.trans
      (atPoint_natural p (Df).incl.toLinearMap (lemma47SplitParabolicPair_adjoint d) Xf)
  exact Eq.mpr (congrArg (fun x : g ↦ x ∈ Df) he)
    (atPoint p (lemma47SplitParabolicPair d).adjoint Xf).property

/-- The actual relative parabolic with the full fine inducing compact
group and its tangent inclusion. -/
def splitStagePair : AlgebraicPair B S where
  inclusion :=
    { toLinearMap := (Q).inclusion.toLinearMap.codRestrict (S).toSubmodule (fun D ↦ by
        change ((Q).inclusion D).val ∈ Df
        rw [splitStage_inclusion_tangent d c f hf]
        exact ((lemma47SplitParabolicPair d).inclusion D).property)
      map_lie' := fun {D E} ↦ Subtype.ext ((Q).inclusion.map_lie D E) }
  adjoint :=
    letI := (Q).adjoint
    (subcomoduleOfAlgebraicPoints («B» := B) (V := Lc) hB (Q).adjoint (S).toSubmodule
      (splitStageSubmodule_stable d c f hf)).instComodule

local notation "R" => splitStagePair d c f hf hB

theorem splitStagePair_adjoint :
    ((S).incl.toLinearMap.rTensor B).comp (R).adjoint.coact =
      (Q).adjoint.coact.comp (S).incl.toLinearMap :=
  letI := (Q).adjoint
  (subcomoduleOfAlgebraicPoints («B» := B) (V := Lc) hB (Q).adjoint (S).toSubmodule
    (splitStageSubmodule_stable d c f hf)).subtype.map_coact

theorem splitStagePair_toFine_adjoint :
    ((splitStageToFine d c).toLinearMap.rTensor B).comp (R).adjoint.coact =
      (lemma47SplitParabolicPair d).adjoint.coact.comp (splitStageToFine d c).toLinearMap := by
  apply LinearMap.ext
  intro X
  apply Module.Flat.rTensor_preserves_injective_linearMap (Df).incl.toLinearMap Subtype.val_injective
  have hR := LinearMap.congr_fun (splitStagePair_adjoint d c f hf hB) X
  have hQ := LinearMap.congr_fun (splitStage_ambient_adjoint d c f hf) X.val
  have hP := LinearMap.congr_fun (lemma47SplitParabolicPair_adjoint d) (splitStageToFine d c X)
  change (Df).incl.toLinearMap.rTensor B
      ((splitStageToFine d c).toLinearMap.rTensor B ((R).adjoint.coact X)) =
        (Df).incl.toLinearMap.rTensor B ((lemma47SplitParabolicPair d).adjoint.coact (splitStageToFine d c X))
  let u := (R).adjoint.coact X
  exact (LinearMap.rTensor_comp_apply B (Df).incl.toLinearMap
      (splitStageToFine d c).toLinearMap u).symm.trans
    ((LinearMap.rTensor_comp_apply B (Lc).incl.toLinearMap (S).incl.toLinearMap u).trans
      ((congrArg ((Lc).incl.toLinearMap.rTensor B) hR).trans (hQ.trans hP.symm)))

/-- The relative inducing datum has the fine Levi as coefficient pair.
The coarse projection and the restriction of the fine projection
therefore yield the original fine projection under composition. -/
def splitStageRelativeData : RelativeNormalizedInductionData Kc Kf := by
  let F := lemma47SplitRelativeData d
  let i := splitStageToFine d c
  let p := (πf).comp i
  have h₁ := splitStagePair_adjoint d c f hf hB
  have h₂ := splitStagePair_toFine_adjoint d c f hf hB
  have hP := lemma47SplitAmbient_preservesBracket d
  have hQ := EnvelopingCoaction.preservesBracket_of_injective _ _ hP
    (Lc).incl Subtype.val_injective (splitStage_ambient_adjoint d c f hf)
  have hR := EnvelopingCoaction.preservesBracket_of_injective _ _ hQ (S).incl Subtype.val_injective h₁
  have hK := EnvelopingCoaction.preservesBracket_of_injective _ _ hP
    (Lf).incl Subtype.val_injective (lemma47SplitLeviPair_adjoint d)
  have hi : i.comp (R).inclusion = (lemma47SplitParabolicPair d).inclusion := by
    apply LieHom.ext
    intro D
    apply Subtype.ext
    exact splitStage_inclusion_tangent d c f hf D
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (X : S) :
      LinearMap.tensorComponent (tangentFunctional B D) ((R).adjoint.coact X) = ⁅(R).inclusion D, X⁆ := by
    let _ := (R).adjoint
    let _ := (lemma47SplitParabolicPair d).adjoint
    let j : Hom ℂ B S Df := ⟨i.toLinearMap, h₂⟩
    have hinj : Function.Injective i :=
      fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (fun x : Df ↦ x.val) he))
    apply hinj
    have he := differential_natural D j X
    have hx := split_adjoint_differential d (lemma47SplitParabolicPair d)
      (lemma47SplitParabolicPair_inclusion d) (lemma47SplitParabolicPair_adjoint d) D (i X)
    exact he.symm.trans (hx.trans
      ((congrArg (fun y : Df ↦ ⁅y, i X⁆) (LieHom.congr_fun hi D)).symm.trans
        (LieHom.map_lie i _ _).symm))
  refine relativeDataOfProjection Kc Kf (Q) (coordinatePairRestriction Kc f) (S) (R) rfl h₁ p
    ?_ ?_ hQ hR hd hK (split_adjoint_differential d Kf (lemma47SplitLeviPair_inclusion d)
      (lemma47SplitLeviPair_adjoint d))
  · exact (congrArg (fun u : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ Df ↦ (πf).comp u) hi).trans
      F.projection_inclusion
  · let _ := (R).adjoint
    let _ := (lemma47SplitParabolicPair d).adjoint
    let _ := (Kf).adjoint
    let u : Hom ℂ B S Df := ⟨i.toLinearMap, h₂⟩
    let v : Hom ℂ B Df Lf := ⟨(πf).toLinearMap, lemma47SplitParabolicProjection_adjoint d⟩
    exact (v.comp u).map_coact

local notation "N" => splitStageRelativeData d c f hf hB
local notation "iR" => (Lc).incl.toLinearMap.comp (N).radicalEmbedding

/-- The relative radical inside the coarse Levi is its intersection
with the fine radical, as a subspace of the original ambient algebra. -/
theorem splitStage_radical_range_iff (X : g) : X ∈ LinearMap.range (iR) ↔
    X ∈ LinearMap.range (lemma47SplitRelativeData d).radicalEmbedding ∧ X ∈ Lc := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (N).radicalEmbedding u ∈ LinearMap.range (N).radicalEmbedding := ⟨u, rfl⟩
    rw [(N).radical_range] at hu
    obtain ⟨Y, hY, he⟩ := hu
    constructor
    · rw [(lemma47SplitRelativeData d).radical_range]
      exact ⟨splitStageToFine d c Y, hY, congrArg Subtype.val he⟩
    · exact ((N).radicalEmbedding u).property
  · rintro ⟨hX, hL⟩
    rw [(lemma47SplitRelativeData d).radical_range] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    let W : S := ⟨⟨Y.val, hL⟩, Y.property⟩
    have hw : W.val ∈ LinearMap.range (N).radicalEmbedding := by
      rw [(N).radical_range]
      exact ⟨W, hY, rfl⟩
    obtain ⟨u, hu⟩ := hw
    exact ⟨u, congrArg Subtype.val hu⟩

private theorem splitStage_levi_real (X : g) (hX : X ∈ Lc) :
    complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) X ∈ Lc := by
  change ϕ (complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) X) ∈ lemma47SplitLeviMatrixLie c
  rw [mem_lemma47SplitLeviMatrixLie]
  change ϕ X ∈ lemma47SplitLeviMatrixLie c at hX
  rw [mem_lemma47SplitLeviMatrixLie] at hX
  intro i j hij
  change (ϕ (complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) X)).val i j = 0
  rw [symplecticComplexification_conjugation, Matrix.map_apply, hX i j hij, map_zero]

/-- Normalization of the relative split parabolic uses the real
structure on its radical, also when the fine Levi is nonabelian. -/
def splitStageNormalizedData : OrdinaryInduction.NormalizedData Kc Kf := by
  apply OrdinaryInduction.normalizedDataOfTraceZero (N)
  intro D
  let i := (iR)
  let V := LinearMap.range i
  let E := LinearEquiv.ofInjective i (Subtype.val_injective.comp (N).radical_injective)
  let A := (N).radical.action ((N).parabolicPair.inclusion D)
  let A' := E.conj A
  let X : g := ((Q).inclusion D).val
  have hX : complexificationLieEquiv (originalSymplecticCartanPair n).theta X = X := by
    apply (originalSymplecticCartanPair n).complexificationTheta_fixed
    exact (originalSymplecticCartanPair n).range_eq_fixed.le
      ⟨coordinateTangentMap rf D, (splitStage_inclusion_tangent d c f hf D).symm⟩
  have hReal (v : g) (hv : v ∈ V) :
      complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) v ∈ V := by
    have h := (splitStage_radical_range_iff d c f hf hB v).mp hv
    exact (splitStage_radical_range_iff d c f hf hB _).mpr
      ⟨lemma47SplitRadical_conjugation d v h.1, splitStage_levi_real c v h.2⟩
  have hA (v : V) : (A' v).val = ⁅X, v.val⁆ := by
    change ((Lc).incl ((N).radicalEmbedding (A (E.symm v)))) = _
    rw [(N).radical_action, LieHom.map_lie]
    exact congrArg (fun z : g ↦ ⁅X, z⁆) (congrArg Subtype.val (E.apply_symm_apply v))
  have htrace := (originalSymplecticCartanPair n).compact_trace_zero_on_real_subspace V hReal X hX A' hA
  rw [LinearMap.trace_conj' A E] at htrace
  exact htrace

local notation "F" => lemma47SplitNormalizedData d
local notation "O" => lemma47SplitNormalizedData c
local notation "M" => splitStageNormalizedData d c f hf hB
local notation "a" => splitStageInclusion d c h
local notation "b" => splitStageProjection d c h
local notation "toFine" => splitStageToFine d c

set_option maxHeartbeats 600000 in
/-- The sequence of coarse, fine and relative radicals is a split
exact sequence of vector spaces. Additivity of the adjoint trace gives
the identity of the three normalizing half-densities. -/
theorem splitStage_halfDensity_add (X : Df) :
    (F).halfDensity.differential X =
      (O).halfDensity.differential (a X) + (M).halfDensity.differential (b X) := by
  let Pc := (πc).toLinearMap.ker
  let Pf := (πf).toLinearMap.ker
  let Ps := ((πf).comp toFine).toLinearMap.ker
  have ha (Y : Pc) : Y.val.val ∈ Df :=
    (splitStage_coarseProjection_mem d c h Y.val).mp (by
      rw [show πc Y.val = 0 from Y.property]
      exact (Df).zero_mem)
  let i : Pc →ₗ[ℂ] Pf :=
    { toFun := fun Y ↦ ⟨⟨Y.val.val, ha Y⟩, by
        let Z : Df := ⟨Y.val.val, ha Y⟩
        have hb : b Z = 0 := Subtype.ext (show πc Y.val = 0 from Y.property)
        change πf Z = 0
        exact (splitStage_projection_comp d c h Z).symm.trans
          ((congrArg ((πf).comp toFine) hb).trans (map_zero ((πf).comp toFine)))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let p : Pf →ₗ[ℂ] Ps :=
    { toFun := fun Y ↦ ⟨b Y.val, (splitStage_projection_comp d c h Y.val).trans Y.property⟩
      map_add' Y Z := Subtype.ext ((b).map_add Y.val Z.val)
      map_smul' z Y := Subtype.ext ((b).map_smul z Y.val) }
  let s : Ps →ₗ[ℂ] Pf :=
    { toFun := fun Y ↦ ⟨toFine Y.val, Y.property⟩
      map_add' Y Z := Subtype.ext ((toFine).map_add Y.val Z.val)
      map_smul' z Y := Subtype.ext ((toFine).map_smul z Y.val) }
  have hi : Function.Injective i := fun _ _ he ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : Pf ↦ x.val.val) he))
  have hex : LinearMap.range i = LinearMap.ker p := by
    ext Y
    constructor
    · rintro ⟨Z, rfl⟩
      exact Subtype.ext (Subtype.ext (show πc Z.val = 0 from Z.property))
    · intro hY
      have hz : πc (a Y.val) = 0 := congrArg (fun x : Ps ↦ x.val.val) hY
      exact ⟨⟨a Y.val, hz⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hs : p.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    apply Subtype.ext
    exact lemma47OriginalSplitLeviProjection_retraction n c Y.val.val
  let Af : Module.End ℂ Pf := (F).kernelAdjoint X
  let Ac : Module.End ℂ Pc := (O).kernelAdjoint (a X)
  let As : Module.End ℂ Ps := (M).kernelAdjoint (b X)
  have hiA : Af.comp i = i.comp Ac :=
    LinearMap.ext fun _ ↦ Subtype.ext (Subtype.ext rfl)
  have hpA : p.comp Af = As.comp p :=
    LinearMap.ext fun Y ↦ Subtype.ext ((b).map_lie X Y.val)
  have he := trace_of_split_exact i p s hi hex hs Af Ac As hiA hpA
  have ht := congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) he
  rw [mul_add] at ht
  exact ((F).halfDensity_eq_kernelTrace X).trans (ht.trans
    (congrArg₂ (fun u v : ℂ ↦ u + v)
      ((O).halfDensity_eq_kernelTrace (a X)).symm
      ((M).halfDensity_eq_kernelTrace (b X)).symm))

theorem splitStage_levi_preservesBracket : EnvelopingCoaction.PreservesBracket (Kc).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ (lemma47SplitAmbient_preservesBracket c)
    (Lc).incl Subtype.val_injective (lemma47SplitLeviPair_adjoint c)

private theorem splitStageToFine_inclusion :
    (toFine).comp (R).inclusion = (lemma47SplitParabolicPair d).inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  exact splitStage_inclusion_tangent d c f hf D

/-- The inner parameter is a restriction of a differential on the
fine parabolic, preserving the full compact coefficient. -/
def splitStageInnerParameter (ν : PairCharacter (F).parabolicData.parabolicPair) :
    PairCharacter (M).parabolicData.parabolicPair :=
  ν.pullbackAlong toFine (splitStageToFine_inclusion d c f hf hB) (splitStagePair_toFine_adjoint d c f hf hB)

/-- The isomorphism of ordinary induction in stages, normalized by composition
of the two evaluations at the identity. -/
def SplitStageEvaluation
    (χ : PairCharacter (O).parabolicData.parabolicPair)
    (ν ξ : PairCharacter (F).parabolicData.parabolicPair)
    (Z : PairModule.{0} Kf) : Prop :=
    let hP := (originalSymplecticCartanPair n).preservesBracket
    let hQ := splitStage_levi_preservesBracket c
    let μ := splitStageInnerParameter d c f hf hB ξ
    (O).StagedEvaluation (M) hP hQ χ μ Z (F) ν

private theorem scalar_bracket_zero (x y : ℂ) : ⁅x, y⁆ = 0 :=
  sub_eq_zero.mpr (mul_comm x y)

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 800000 in
/-- Normalize induction in stages for a refinement of a real split
flag with any of its ordinary Levi coefficients. The comparison is
specified by the composite inducing evaluation. -/
theorem splitStage_exists_iso
    (χ : PairCharacter (O).parabolicData.parabolicPair)
    (ν ξ : PairCharacter (F).parabolicData.parabolicPair)
    (hχ : (χ.value : C) = 1) (hν : (ν.value : B) = 1) (hξ : (ξ.value : B) = 1)
    (hAdd : ∀ X : Df, ν.differential X = χ.differential (a X) + ξ.differential (toFine (b X)))
    (Z : PairModule.{0} Kf) :
    SplitStageEvaluation d c f hf hB χ ν ξ Z := by
  unfold SplitStageEvaluation
  intro hP hQ μ
  let i : Lc →ₗ⁅ℂ⁆ Dc := LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n c)
  have hi : i.comp (Kc).inclusion = (lemma47SplitParabolicPair c).inclusion := rfl
  have hia : (i.toLinearMap.rTensor C).comp (Kc).adjoint.coact =
      (lemma47SplitParabolicPair c).adjoint.coact.comp i.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Module.Flat.rTensor_preserves_injective_linearMap (Dc).incl.toLinearMap Subtype.val_injective
    change (Dc).incl.toLinearMap.rTensor C (i.toLinearMap.rTensor C ((Kc).adjoint.coact x)) = _
    exact (LinearMap.rTensor_comp_apply C (Dc).incl.toLinearMap i.toLinearMap
      ((Kc).adjoint.coact x)).symm.trans
      ((LinearMap.congr_fun (lemma47SplitLeviPair_adjoint c) x).trans
        (LinearMap.congr_fun (lemma47SplitParabolicPair_adjoint c) (i x)).symm)
  let χs : Bool → PairCharacter (O).parabolicData.parabolicPair :=
    fun which ↦ if which then χ else (O).halfDensity
  let ζ := PairCharacter.finiteTrivialSum χs (fun which ↦ by cases which <;> first | exact hχ | rfl)
  have hζ (X : Dc) : ζ.differential X = (O).halfDensity.differential X + χ.differential X := by
    change (∑ which : Bool, (χs which).differential.toLinearMap) X = _
    simp [χs, add_comm]
    rfl
  let ψ := (OrdinaryInduction.trivialCompactScale _ ζ (fun t ↦ by
    calc
      _ = tangentFunctional C t (1 : C) := ζ.tangent t
      _ = 0 := by
        change Coalgebra.counit («R» := ℂ) (t.val 1) = 0
        rw [t.val.map_one_eq_zero, map_zero]) (-1)).pullbackAlong i hi hia
  have hsection : (πc).comp i = LieHom.id := by
    apply LieHom.ext
    intro x
    exact lemma47OriginalSplitLeviProjection_retraction n c x
  have hproj : (πf) = ((πf).comp toFine).comp b := by
    apply LieHom.ext
    intro X
    exact (splitStage_projection_comp d c h X).symm
  have hr := congrArg (fun t : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] B ↦
    t.toCoalgHom.toLinearMap) hf
  have hd (X : Df) : (F).halfDensity.differential X + ν.differential X =
      (O).halfDensity.differential (a X) + χ.differential (a X) +
        ((M).halfDensity.differential (b X) + μ.differential (b X)) :=
    (congrArg₂ (fun u v : ℂ ↦ u + v)
      (splitStage_halfDensity_add d c h f hf hB X) (hAdd X)).trans (add_add_add_comm _ _ _ _)
  have hdNil (X : Dc) (hX : πc X = 0) :
      (O).halfDensity.differential X + χ.differential X = 0 := by
    obtain ⟨u, v, rfl⟩ := lemma47SplitLeviProjection_kernel_exists_bracket c X hX
    exact (hζ _).symm.trans ((ζ.differential.map_lie u v).trans (scalar_bracket_zero _ _))
  have hψd (x : Lc) : ψ.differential x =
      -((O).halfDensity.differential (i x) + χ.differential (i x)) :=
    (neg_one_mul (ζ.differential (i x))).trans (congrArg Neg.neg (hζ (i x)))
  have hIso := (O).stagedEvaluation_of_nested_parabolics (M) hP hQ χ μ Z (F) ν
    i hsection (lemma47SplitLeviPair_inclusion c) (lemma47SplitLeviPair_adjoint c)
    a b toFine rfl rfl rfl hproj (splitStage_contains_coarse_radical d c h)
    hr hd hdNil ψ rfl hψd hν hξ hχ
    (lemma47_original_parabolic_compact_tangent_span n c)
    (zeroSignStage_tangent_span c Df (splitStage_fine_le_coarse d c h)
      (lemma47_original_parabolic_compact_tangent_span n d))
  with_reducible assumption

include h in
/-- Splitting the evaluation of the parameter on every positive axis
is sufficient for the stages isomorphism. The signed partners enter
through oddness of each of the three block functions. -/
theorem splitStage_exists_iso_of_exponents
    (φ ψ ω : ℝ → ℂ)
    (hφ : ∀ t, φ (-t) = -φ t) (hψ : ∀ t, ψ (-t) = -ψ t) (hω : ∀ t, ω (-t) = -ω t)
    (hAdd : ∀ i, φ (d i) = ψ (c i) + ω (d i)) (Z : PairModule.{0} Kf) :
    SplitStageEvaluation d c f hf hB (zeroPrincipalStageParameter c ψ)
      (zeroPrincipalStageParameter d φ) (zeroPrincipalStageParameter d ω) Z := by
  have hd (X : Df) : (zeroPrincipalStageParameter d φ).differential X =
      (zeroPrincipalStageParameter c ψ).differential (a X) +
        (zeroPrincipalStageParameter d ω).differential (toFine (b X)) := by
    rw [zeroPrincipalStageParameter_differential d φ hφ, zeroPrincipalStageParameter_differential c ψ hψ,
      zeroPrincipalStageParameter_differential d ω hω, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change φ (d i) * (ϕ X.val).val (.inl i) (.inl i) =
      ψ (c i) * (ϕ X.val).val (.inl i) (.inl i) +
        ω (d i) * (ϕ (πc (a X)).val).val (.inl i) (.inl i)
    rw [zeroPrincipalStage_projection_diagonal, hAdd, add_mul] <;> rfl
  exact splitStage_exists_iso d c h f hf hB (zeroPrincipalStageParameter c ψ)
    (zeroPrincipalStageParameter d φ) (zeroPrincipalStageParameter d ω) rfl rfl rfl hd Z

include h in
/-- Along a twist of the coarse coefficient, the inner induction is
one fixed module, with compatible compact evaluation at every parameter. -/
theorem splitStage_exists_iso_for_central_twist {Λ : Type*}
    (φ ψ : Λ → ℝ → ℂ) (ω : ℝ → ℂ)
    (hφ : ∀ v t, φ v (-t) = -φ v t) (hψ : ∀ v t, ψ v (-t) = -ψ v t)
    (hω : ∀ t, ω (-t) = -ω t)
    (hAdd : ∀ v i, φ v (d i) = ψ v (c i) + ω (d i)) (Z : PairModule.{0} Kf) :
    ∃ (f₀ : C →ₐc[ℂ] B) (hf₀ : f₀.comp rc = rf),
      ∀ v, SplitStageEvaluation d c f₀ hf₀ hB (zeroPrincipalStageParameter c (ψ v))
        (zeroPrincipalStageParameter d (φ v)) (zeroPrincipalStageParameter d ω) Z := by
  obtain ⟨f₀, hf₀⟩ := exists_splitStageCompactRestriction d c h
  exact ⟨f₀, hf₀, fun v ↦ splitStage_exists_iso_of_exponents d c h f₀ hf₀ hB
    (φ v) (ψ v) ω (hφ v) (hψ v) hω (hAdd v) Z⟩

end ClassicalFPP.SectionFour
