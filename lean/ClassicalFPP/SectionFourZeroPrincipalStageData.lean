import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ProjectionFromPresentation
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.AppBuilder
import ClassicalFPP.SplitTemperedInduction
import ClassicalFPP.SectionFourZeroPrincipalHaarTrace
import ClassicalFPP.SectionFourLemma47Normalization
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter
import ClassicalFPP.SectionFourLemma47CompactKernel
import ClassicalFPP.SectionFourContentStagesRelativeData
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.RationalComoduleCorestrictionSubmodule
import ClassicalFPP.SectionFourFilteredDeterminant
import ClassicalFPP.OrdinaryInductionStages
import ClassicalFPP.PairCharacterPullbackSum
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection
import ClassicalFPP.SectionFourCentralZeroFineClassification
import ClassicalFPP.SectionFourSymplecticCartan

/-! The original minimal inducing datum inside a split flag Levi. -/

noncomputable section

open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- The original minimal flag has no repeated signed diagonal entries. -/
theorem zeroPrincipalSplitGrading_signed_injective {r : ℕ} :
    Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (zeroPrincipalSplitGrading r)) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · change (r : ℝ) - i.val = (r : ℝ) - j.val at h
    exact congrArg Sum.inl (Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith)))
  · change (r : ℝ) - i.val = -((r : ℝ) - j.val) at h
    have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) < r := by exact_mod_cast j.isLt
    linarith
  · change -((r : ℝ) - i.val) = (r : ℝ) - j.val at h
    have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) < r := by exact_mod_cast j.isLt
    linarith
  · change -((r : ℝ) - i.val) = -((r : ℝ) - j.val) at h
    exact congrArg Sum.inr (Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith)))

variable {n : ℕ} (c : Fin n → ℝ)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ZeroSignCoordinateAlgebra n
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c

private local instance : Module.Free ℂ C := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ C := Module.Flat.of_free
private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free

local notation "L" => lemma47OriginalSplitLeviLie n c
local notation "P" => lemma47SplitLeviPair c
local notation "r" => lemma47SplitCompactComplexRestriction c
local notation "s" => zeroSignRestriction n

/-- The literal finite sign subgroup of the original minimal parabolic
lies in every split flag Levi in the original diagonal coordinates. -/
theorem zeroSignRestriction_factors_splitCompact : ∃ f : C →ₐc[ℂ] B, f.comp r = s := by
  apply exists_lemma47SplitCompactBialg_factor c s
  rw [show (s).toAlgHom = zeroSignRestrictionAlgHom n from rfl,
    zeroSignRestrictionAlgHom_matrix, zeroSignMatrix_diagonal,
    lemma47ComplexSplitElement_matrix, Matrix.diagonal_map (map_zero _)]
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- The original minimal parabolic restricted to the actual split Levi. -/
def zeroPrincipalStageParabolic : LieSubalgebra ℂ L :=
  (zeroSplitParabolic n).comap (L).incl

local notation "S" => zeroPrincipalStageParabolic c

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)

local notation "O" => coordinateRestrictedPair P f

include f hf in
theorem zeroPrincipalStageAmbient_adjoint :
    ((L).incl.toLinearMap.rTensor B).comp (O).adjoint.coact =
      (zeroSignAmbientPair n).adjoint.coact.comp (L).incl.toLinearMap := by
  let _ := (P).adjoint
  let _ := (lemma47SplitAmbientPair c).adjoint
  let _ := corestrictRationalComodule f.toCoalgHom (P).adjoint
  let _ := corestrictRationalComodule f.toCoalgHom (lemma47SplitAmbientPair c).adjoint
  let j : Hom ℂ C L g := ⟨(L).incl.toLinearMap, lemma47SplitLeviPair_adjoint c⟩
  have h : ((L).incl.toLinearMap.rTensor B).comp
      (corestrictRationalComodule f.toCoalgHom (P).adjoint).coact =
      (corestrictRationalComodule f.toCoalgHom (lemma47SplitAmbientPair c).adjoint).coact.comp
        (L).incl.toLinearMap :=
    (corestrictHom («C» := C) (D := B) (M := L) (N := g) f.toCoalgHom j).map_coact
  have hfull : corestrictRationalComodule f.toCoalgHom (lemma47SplitAmbientPair c).adjoint =
      (zeroSignAmbientPair n).adjoint := by
    change corestrictRationalComodule f.toCoalgHom
      (corestrictRationalComodule (r).toCoalgHom (originalSymplecticCartanPair n).adjoint) = _
    simp only [corestrictRationalComodule_comp, hf, zeroSignAmbientPair, coordinateRestrictedPair]
  rw [← hfull]
  exact h

section InnerFlag

variable (D : LieSubalgebra ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ))
  (hD : ∀ (p : ZeroSignCoordinateAlgebra n →ₐ[ℂ] ℂ)
    (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ),
    X ∈ D → atPoint p (zeroSignAmbientPair n).adjoint X ∈ D)

include f hf D hD

local notation "S'" => D.comap (L).incl

private theorem zeroSignStageParabolic_stable
    (p : B →ₐ[ℂ] ℂ) (X : L) (hX : X ∈ S') : atPoint p (O).adjoint X ∈ S' := by
  change ((atPoint p (O).adjoint X : L) : g) ∈ D
  have he := atPoint_natural (c := (O).adjoint) (d := (zeroSignAmbientPair n).adjoint)
    p (L).incl.toLinearMap (zeroPrincipalStageAmbient_adjoint c f hf) X
  exact (congrArg (fun Y : g ↦ Y ∈ D) he).mp (hD p X.val hX)

/-- The parabolic inside the split Levi, with the full original finite
sign action. The compact tangent is zero. -/
def zeroSignStageParabolicPair : GKCoordinates B S' where
  inclusion := 0
  adjoint :=
    letI := (O).adjoint
    (subcomoduleOfAlgebraicPoints («B» := B) (V := L) (zeroSign_algebraicPointsSeparate n) (O).adjoint
      (S').toSubmodule (zeroSignStageParabolic_stable c f hf D hD)).instComodule

local notation "Q'" => zeroSignStageParabolicPair c f hf D hD

theorem zeroSignStageParabolic_adjoint :
    ((S').incl.toLinearMap.rTensor B).comp (Q').adjoint.coact =
      (O).adjoint.coact.comp (S').incl.toLinearMap :=
  let _ := (O).adjoint
  let _ := (Q').adjoint
  (subcomoduleOfAlgebraicPoints («B» := B) (V := L) (zeroSign_algebraicPointsSeparate n) (O).adjoint
    (S').toSubmodule (zeroSignStageParabolic_stable c f hf D hD)).subtype.map_coact

def zeroSignStageAmbientPresentation : (O).Presentation :=
  (zeroSignAmbientPresentation n).subalgebra (O) (by
    apply LieHom.ext
    intro X
    rw [zeroSign_tangent_eq_zero X, map_zero, map_zero])
    (zeroPrincipalStageAmbient_adjoint c f hf)

theorem zeroSignStageParabolic_inclusion :
    (S').incl.comp (Q').inclusion = (O).inclusion := by
  apply LieHom.ext
  intro X
  rw [zeroSign_tangent_eq_zero X, map_zero, map_zero]

instance (priority := 100) zeroSignStageParabolicPresentation : (Q').Presentation :=
  (zeroSignStageAmbientPresentation c f hf).subalgebra (Q')
    (zeroSignStageParabolic_inclusion c f hf D hD) (zeroSignStageParabolic_adjoint c f hf D hD)

set_option maxHeartbeats 4000000 in
/-- The inner normalized ordinary induction has exactly the original
finite sign coefficient, with Lie differential zero at parameter zero. -/
def zeroSignStageNormalizedData : OrdinaryInduction.NormalizedData P (zeroSignCartanPair n) := by
  letI := zeroSignStageAmbientPresentation c f hf
  let M := relativeDataFromPresentation P (zeroSignCartanPair n) (O) (coordinatePairRestriction P f)
    (S') (Q') (zeroSignStageParabolic_inclusion c f hf D hD)
    (zeroSignStageParabolic_adjoint c f hf D hD) 0 (by ext X i; exact Fin.elim0 i)
    (by
      apply LinearMap.ext
      intro X
      change (0 : S' →ₗ[ℂ] (Fin 0 → ℂ)).rTensor B ((Q').adjoint.coact X) =
        (zeroSignCartanPair n).adjoint.coact (0 : Fin 0 → ℂ)
      rw [LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero])
  exact OrdinaryInduction.normalizedDataOfTraceZero M (fun X ↦ by
    rw [zeroSign_tangent_eq_zero X, map_zero M.parabolicPair.inclusion,
      map_zero M.radical.action, map_zero])

end InnerFlag

abbrev zeroPrincipalStageParabolicPair : GKCoordinates B S :=
  zeroSignStageParabolicPair c f hf (zeroSplitParabolic n) (zeroSplitParabolic_sign_stable n)

local notation "Q" => zeroPrincipalStageParabolicPair c f hf

abbrev zeroPrincipalStageNormalizedData : OrdinaryInduction.NormalizedData P (zeroSignCartanPair n) :=
  zeroSignStageNormalizedData c f hf (zeroSplitParabolic n) (zeroSplitParabolic_sign_stable n)

/-- If a parabolic spans the ambient algebra together with the compact
tangent, its intersection with a coarser Levi spans that Levi together
with the coarse compact tangent. -/
theorem zeroSignStage_tangent_span (parabolic : LieSubalgebra ℂ g)
    (hle : parabolic ≤ lemma47OriginalSplitParabolicLie n c)
    (hspan : parabolic.toSubmodule ⊔ (originalSymplecticCartanPair n).inclusion.range.toSubmodule = ⊤) :
    (parabolic.comap (L).incl).toSubmodule ⊔ (P).inclusion.range.toSubmodule = ⊤ := by
  let K := originalSymplecticCartanPair n
  apply top_unique
  intro X _
  have hx : X.val ∈ parabolic.toSubmodule ⊔ K.inclusion.range.toSubmodule :=
    hspan ▸ Submodule.mem_top
  obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp hx
  have hZp : Z ∈ lemma47OriginalSplitParabolicLie n c := by
    have he : Z = X.val - Y := eq_sub_of_add_eq (by simpa only [add_comm] using hYZ)
    rw [he]
    exact (lemma47OriginalSplitParabolicLie n c).sub_mem
      (lemma47OriginalSplitLevi_le_parabolic n c X.property) (hle hY)
  have hZ' : Z ∈ (lemma47SplitAmbientPair c).inclusion.range := by
    rw [lemma47SplitCompactTangent_range]
    exact ⟨hZ, hZp⟩
  obtain ⟨D, hD⟩ := hZ'
  have hZL : Z ∈ L := hD ▸ lemma47SplitAmbientPair_inclusion_mem_levi c D
  have hYL : Y ∈ L := by
    rw [show Y = X.val - Z from eq_sub_of_add_eq hYZ]
    exact (L).sub_mem X.property hZL
  refine Submodule.mem_sup.mpr ⟨⟨Y, hYL⟩, hY, (P).inclusion D, ⟨D, rfl⟩, ?_⟩
  apply Subtype.ext
  change Y + (lemma47SplitAmbientPair c).inclusion D = X.val
  exact (congrArg (fun W : g ↦ Y + W) hD).trans hYZ

/-- The original minimal parabolic in the coarse Levi satisfies the
tangent spanning hypothesis for ordinary induction in stages. -/
theorem zeroPrincipalStage_tangent_span
    (hle : zeroSplitParabolic n ≤ lemma47OriginalSplitParabolicLie n c) :
    (S).toSubmodule ⊔ (P).inclusion.range.toSubmodule = ⊤ := by
  apply zeroSignStage_tangent_span c (zeroSplitParabolic n) hle
  rw [(originalSymplecticCartanPair n).range_eq_fixed]
  exact zeroSplitParabolic_tangent_sum

/-- The inner parabolic intersects the coarse compact tangent trivially,
as it is contained in the original minimal parabolic. -/
theorem zeroPrincipalStage_tangent_disjoint :
    Disjoint (S).toSubmodule (P).inclusion.range.toSubmodule := by
  apply Submodule.disjoint_def.mpr
  intro X hX hK
  obtain ⟨D, hD⟩ := hK
  let K := originalSymplecticCartanPair n
  have hc : X.val ∈ K.inclusion.range := by
    refine ⟨coordinateTangentMap r D, ?_⟩
    exact congrArg Subtype.val hD
  rw [K.range_eq_fixed] at hc
  exact Subtype.ext (Submodule.disjoint_def.mp zeroSplitParabolic_tangent_disjoint X.val hX hc)

section Projections

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "p" => lemma47OriginalSplitParabolicLie n c

variable (h : ∀ (i j : Fin n ⊕ Fin n), w c i < w c j →
  w (zeroPrincipalSplitGrading n) i < w (zeroPrincipalSplitGrading n) j)

include h in
/-- The actual minimal parabolic lies in the coarse split flag. -/
theorem zeroPrincipalStage_parabolic_le : zeroSplitParabolic n ≤ p := by
  rw [zeroPrincipal_parabolic_eq_splitFlag]
  exact fun _ hx ↦ lemma47SplitParabolic_le_of_signed_order _ _ h hx

include h in
/-- The coarse projection takes the minimal parabolic onto its
intersection with the coarse Levi, and its kernel is contained in the
minimal parabolic. -/
theorem zeroPrincipalStage_projection_mem_iff (X : p) :
    (lemma47OriginalSplitLeviProjection n c X).val ∈ zeroSplitParabolic n ↔
      X.val ∈ zeroSplitParabolic n := by
  rw [zeroPrincipal_parabolic_eq_splitFlag]
  obtain ⟨_, _, hm, _⟩ := lemma47OriginalSplitLeviProjection_stages n (zeroPrincipalSplitGrading n) c h
  exact hm X

/-- Inclusion of the inner parabolic into the original minimal parabolic. -/
def zeroPrincipalStage_inclusion : S →ₗ⁅ℂ⁆ zeroSplitParabolic n :=
  { toLinearMap := ((L).incl.comp (S).incl).toLinearMap.codRestrict _ Subtype.property
    map_lie' := fun {X Y} ↦ Subtype.ext (((L).incl.comp (S).incl).map_lie X Y) }

include h in
/-- The map between the two parabolics used in induction in stages. -/
def zeroPrincipalStage_projection : zeroSplitParabolic n →ₗ⁅ℂ⁆ S := by
  let a := LieSubalgebra.inclusion (zeroPrincipalStage_parabolic_le c h)
  let b := (lemma47OriginalSplitLeviProjection n c).comp a
  exact
    { toLinearMap := b.toLinearMap.codRestrict _
        (fun X ↦ (zeroPrincipalStage_projection_mem_iff c h (a X)).mpr X.property)
      map_lie' := fun {X Y} ↦ Subtype.ext (b.map_lie X Y) }

theorem zeroPrincipalStage_projection_inclusion :
    (zeroPrincipalStage_projection c h).comp (zeroPrincipalStage_inclusion c) = LieHom.id := by
  apply LieHom.ext
  intro X
  apply Subtype.ext
  change lemma47OriginalSplitLeviProjection n c
    ⟨X.val.val, _⟩ = X.val
  exact lemma47OriginalSplitLeviProjection_retraction n c X.val

theorem zeroPrincipalStage_radical_le (X : p) (hX : lemma47OriginalSplitLeviProjection n c X = 0) :
    ∃ Y : zeroSplitParabolic n, LieSubalgebra.inclusion (zeroPrincipalStage_parabolic_le c h) Y = X := by
  have hY := (zeroPrincipalStage_projection_mem_iff c h X).mp
    (by rw [hX]; exact (zeroSplitParabolic n).zero_mem)
  exact ⟨⟨X.val, hY⟩, Subtype.ext rfl⟩

include h in
private def zeroPrincipalStage_radicalEmbedding :
    (lemma47SplitRelativeData c).radical.V →ₗ[ℂ] zeroSplitParabolic n := by
  let D := lemma47SplitRelativeData c
  refine D.radicalEmbedding.codRestrict _ fun x ↦ ?_
  have hx : D.radicalEmbedding x ∈ LinearMap.range D.radicalEmbedding := ⟨x, rfl⟩
  rw [D.radical_range] at hx
  obtain ⟨Y, hY, he⟩ := Submodule.mem_map.mp hx
  have hy : lemma47OriginalSplitLeviProjection n c Y = 0 := hY
  have hm := (zeroPrincipalStage_projection_mem_iff c h Y).mp
    (by rw [hy]; exact (zeroSplitParabolic n).zero_mem)
  exact he ▸ hm

set_option maxHeartbeats 550000 in
/-- Additivity of the adjoint trace for the original minimal parabolic,
the outer radical, and the actual parabolic inside the coarse Levi. -/
theorem zeroPrincipalStage_trace_add (X : zeroSplitParabolic n) :
    let D := lemma47SplitRelativeData c
    let X' := LieSubalgebra.inclusion (zeroPrincipalStage_parabolic_le c h) X
    LinearMap.trace ℂ (zeroSplitParabolic n) (LieAlgebra.ad ℂ (zeroSplitParabolic n) X) =
      LinearMap.trace ℂ D.radical.V (D.radical.action X') +
      LinearMap.trace ℂ S (LieAlgebra.ad ℂ S (zeroPrincipalStage_projection c h X)) := by
  intro D X'
  let i := zeroPrincipalStage_radicalEmbedding c h
  let b := zeroPrincipalStage_projection c h
  let j := zeroPrincipalStage_inclusion c
  let k := LieSubalgebra.inclusion (zeroPrincipalStage_parabolic_le c h)
  have hi : Function.Injective i := by
    intro u v he
    apply D.radical_injective
    exact congrArg (fun z : zeroSplitParabolic n ↦ z.val) he
  have hi₀ (u : D.radical.V) : b (i u) = 0 := by
    let l : (p) →ₗ[ℂ] g := (p).incl.toLinearMap
    let N : Submodule ℂ (p) := LinearMap.ker (lemma47OriginalSplitLeviProjection n c).toLinearMap
    have hrange : LinearMap.range D.radicalEmbedding = N.map l := D.radical_range
    have hu : D.radicalEmbedding u ∈ N.map l := hrange ▸ LinearMap.mem_range_self _ u
    obtain ⟨Y, hY, he⟩ : ∃ Y : (p), Y ∈ N ∧ l Y = D.radicalEmbedding u :=
      Submodule.mem_map.mp hu
    apply Subtype.ext
    change lemma47OriginalSplitLeviProjection n c (k (i u)) = 0
    rw [show k (i u) = Y from Subtype.ext he.symm]
    exact hY
  have hex : LinearMap.range i = LinearMap.ker b.toLinearMap := by
    ext Y
    constructor
    · rintro ⟨u, rfl⟩
      exact hi₀ u
    · intro hY
      have hk : lemma47OriginalSplitLeviProjection n c (k Y) = 0 := congrArg Subtype.val hY
      have he : Y.val ∈ LinearMap.range D.radicalEmbedding := by
        rw [D.radical_range]
        exact Submodule.mem_map.mpr ⟨k Y, hk, rfl⟩
      obtain ⟨u, hu⟩ := he
      exact ⟨u, Subtype.ext hu⟩
  apply trace_of_split_exact i b.toLinearMap j.toLinearMap hi hex
  · exact congrArg LieHom.toLinearMap (zeroPrincipalStage_projection_inclusion c h)
  · apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact (D.radical_action X' u).symm
  · apply LinearMap.ext
    intro Y
    exact b.map_lie X Y

set_option maxHeartbeats 1200000 in
/-- The normalized stages use the same half-density as direct
ordinary induction from the original minimal parabolic. -/
theorem zeroPrincipalStage_halfDensity_add (X : zeroSplitParabolic n) :
    (zeroOrdinaryNormalizedData n).halfDensity.differential X =
      (lemma47SplitNormalizedData c).halfDensity.differential
        (LieSubalgebra.inclusion (zeroPrincipalStage_parabolic_le c h) X) +
      (zeroPrincipalStageNormalizedData c f hf).halfDensity.differential
        (zeroPrincipalStage_projection c h X) := by
  have hN := (zeroOrdinaryNormalizedData n).halfTrace_eq_adjoint_of_projection_zero rfl X
  have hM := (zeroPrincipalStageNormalizedData c f hf).halfTrace_eq_adjoint_of_projection_zero
    rfl (zeroPrincipalStage_projection c h X)
  have hF := (lemma47SplitNormalizedData c).halfTrace
    (LieSubalgebra.inclusion (zeroPrincipalStage_parabolic_le c h) X)
  have ht := congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) (zeroPrincipalStage_trace_add c h X)
  rw [mul_add] at ht
  exact hN.trans (ht.trans (congrArg₂ (fun (leftScalar : ℂ) (rightScalar : ℂ) ↦ leftScalar + rightScalar) hF.symm hM.symm))

end Projections

section Character

local notation "e" => symplecticComplexification (I := Fin n)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
local notation "J" => (Finset.univ.image w : Finset ℝ)
local notation "p" => lemma47OriginalSplitParabolicLie n c

/-- Assign half the prescribed exponent to each signed block. For an
odd exponent function, the positive and negative blocks together give
the original exponent on each ordinary axis. -/
def zeroPrincipalStageParameter (φ : ℝ → ℂ) : PairCharacter (lemma47SplitParabolicPair c) :=
  lemma47SplitDeterminantParameters c (fun a : J ↦ a.val) (fun a ↦ φ a.val / 2)

theorem zeroPrincipalStage_projection_diagonal (X : p) (i : Fin n ⊕ Fin n) :
    ((e) (lemma47OriginalSplitLeviProjection n c X).val).val i i = ((e) X.val).val i i := by
  let Y : lemma47SplitParabolicMatrixLie («S» := ℂ) c := ⟨(e) X.val, X.property⟩
  change ((e) ((e).symm (lemma47SplitLeviProjection c Y).val)).val i i = _
  rw [(e).apply_symm_apply]
  change (if w i = w i then ((e) X.val).val i i else 0) = _
  rw [if_pos rfl]

set_option maxHeartbeats 4000000 in
theorem zeroPrincipalStageParameter_differential (φ : ℝ → ℂ)
    (hφ : ∀ x, φ (-x) = -φ x) (X : p) :
    (zeroPrincipalStageParameter c φ).differential X =
      ∑ i : Fin n, φ (c i) * ((e) X.val).val (.inl i) (.inl i) := by
  classical
  let M := ((e) X.val).val
  let a (i : Fin n ⊕ Fin n) : J := ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩
  have hdiag (i : Fin n) : M (.inr i) (.inr i) = -M (.inl i) (.inl i) := by
    simpa only [M, Matrix.toBlocks₂₂, Matrix.toBlocks₁₁, Matrix.of_apply,
      Matrix.neg_apply, Matrix.transpose_apply] using
      congrArg (fun matrix : Matrix (Fin n) (Fin n) ℂ ↦ matrix i i)
        (symplectic_diagonal_blocks ((e) X.val))
  unfold zeroPrincipalStageParameter
  rw [lemma47SplitDeterminantParameters_differential c (fun j : J ↦ j.val)
    (fun j ↦ φ j.val / 2) X]
  calc
    (∑ j : J, φ j.val / 2 * lemma47SplitFibreTrace c j.val
        ((lemma47OriginalSplitLeviProjection n c) X)) =
      ∑ j : J, ∑ i : {i // a i = j}, φ (w i.val) / 2 * M i.val i.val := by
      apply Finset.sum_congr rfl
      intro j _
      let E : lemma47SplitFibre c j.val ≃ {i // a i = j} :=
        { toFun := fun i ↦ ⟨i.val, Subtype.ext i.property⟩
          invFun := fun i ↦ ⟨i.val, congrArg Subtype.val i.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      change φ j.val / 2 * (∑ i : lemma47SplitFibre c j.val,
        ((e) (lemma47OriginalSplitLeviProjection n c X).val).val i.val i.val) = _
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv E
      intro i
      change φ j.val / 2 * ((e) (lemma47OriginalSplitLeviProjection n c X).val).val i.val i.val =
        φ (w i.val) / 2 * M i.val i.val
      rw [zeroPrincipalStage_projection_diagonal, i.property]
    _ = ∑ i : Fin n ⊕ Fin n, φ (w i) / 2 * M i i :=
      Fintype.sum_fiberwise a (fun i : Fin n ⊕ Fin n ↦ φ (w i) / 2 * M i i)
    _ = _ := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change φ (c i) / 2 * M (.inl i) (.inl i) +
        φ (-c i) / 2 * M (.inr i) (.inr i) = _
      rw [hφ, hdiag]
      ring

/-- Evaluation of the outer character agrees with the original split
character on the minimal parabolic, for the prescribed parameter row. -/
theorem zeroPrincipalStageParameter_restrict (φ : ℝ → ℂ) (hφ : ∀ x, φ (-x) = -φ x)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (hν : ∀ i, ν (Pi.single i 1) = φ (c i))
    (hle : zeroSplitParabolic n ≤ p) (X : zeroSplitParabolic n) :
    (zeroPrincipalStageParameter c φ).differential (LieSubalgebra.inclusion hle X) =
      (zeroSplitParameterCharacter n ν).differential X := by
  rw [zeroPrincipalStageParameter_differential c φ hφ]
  let z := zeroSplitProjection n X
  change (∑ i, φ (c i) * z i) = ν z
  have hz : (∑ i, z i • Pi.single i (1 : ℂ)) = z := by
    funext j
    simp [Pi.single_apply]
  conv_rhs => rw [← hz]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hν, smul_eq_mul, mul_comm]

end Character

section Comparison

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "p" => lemma47OriginalSplitParabolicLie n c
local notation "K" => originalSymplecticCartanPair n
local notation "N" => zeroOrdinaryNormalizedData n
local notation "F" => lemma47SplitNormalizedData c
local notation "M" => zeroPrincipalStageNormalizedData c f hf

theorem zeroPrincipalStage_levi_preservesBracket : EnvelopingCoaction.PreservesBracket (P).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ (lemma47SplitAmbient_preservesBracket c)
    (L).incl Subtype.val_injective (lemma47SplitLeviPair_adjoint c)

/-- The trivial continuous parameter for induction inside the coarse Levi. -/
def zeroPrincipalStageZeroCharacter : PairCharacter (Q) :=
  OrdinaryInduction.trivialCompactScale (Q) (M).halfDensity
    (fun D ↦ by rw [zeroSign_tangent_eq_zero D]; simp) 0

/-- The fixed intermediate coefficient for the original finite sign datum. -/
abbrev zeroPrincipalStageCoefficient (Z : Representations.{0} (zeroSignCartanPair n)) : Representations.{0} P :=
  ((M).parameterFunctor (zeroPrincipalStageZeroCharacter c f hf)
    (zeroPrincipalStage_levi_preservesBracket c)).obj Z

end Comparison

end ClassicalFPP.SectionFour
