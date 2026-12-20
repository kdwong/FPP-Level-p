import ClassicalFPP.SectionFourZeroSignWallCircle
import ClassicalFPP.SectionFourSignAlgebraicRankOne
import ClassicalFPP.SectionFourStagedEvaluation

/-! Evaluation at the identity for a nested pair of minimal and coarse flags. -/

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

private theorem zeroSignFlagStageOuter_tangent_zero (t : AlgebraicGroupLieAlgebra ℂ C) :
    (O).halfDensity.differential ((O).parabolicData.parabolicPair.inclusion t) = 0 := by
  rw [(O).halfDensity.tangent, (O).compact_trivial]
  change Coalgebra.counit (R := ℂ) (t.val 1) = 0
  rw [t.val.map_one_eq_zero, map_zero]

/-- The entire continuous character is put in the intermediate
coefficient, so the outer continuous character is trivial. -/
def zeroSignFlagStageOuterCharacter : PairCharacter (O).parabolicData.parabolicPair :=
  OrdinaryInduction.trivialCompactScale _ (O).halfDensity (zeroSignFlagStageOuter_tangent_zero c) 0

section Nested

variable (h : ∀ i j : Fin n ⊕ Fin n, w c i < w c j → w a i < w a j)

include h in
private theorem zeroSignFlagStage_le : D ≤ D' :=
  fun _ hx ↦ lemma47SplitParabolic_le_of_signed_order a c h hx

local notation "u" => LieSubalgebra.inclusion (zeroSignFlagStage_le a c h)
local notation "k" => zeroSignFlagStageInclusion a c

include h in
private theorem zeroSignFlagStage_projection_mem (X : D') :
    (lemma47OriginalSplitLeviProjection n c X).val ∈ D ↔ X.val ∈ D := by
  obtain ⟨_, _, hmem, _⟩ := lemma47OriginalSplitLeviProjection_stages n a c h
  exact hmem X

private def zeroSignFlagStageProjection : D →ₗ⁅ℂ⁆ S := by
  let b := (lemma47OriginalSplitLeviProjection n c).comp u
  exact
    { toLinearMap := b.toLinearMap.codRestrict _
        (fun X ↦ (zeroSignFlagStage_projection_mem a c h (u X)).mpr X.property)
      map_lie' := fun {X Y} ↦ Subtype.ext (b.map_lie X Y) }

local notation "b" => zeroSignFlagStageProjection a c h

private theorem zeroSignFlagStage_projection_inclusion : (b).comp k = LieHom.id := by
  apply LieHom.ext
  intro X
  apply Subtype.ext
  exact lemma47OriginalSplitLeviProjection_retraction n c X.val

private theorem zeroSignFlagStage_radical_le (X : D') (hX : lemma47OriginalSplitLeviProjection n c X = 0) :
    ∃ Y : D, u Y = X := by
  have hY := (zeroSignFlagStage_projection_mem a c h X).mp
    (by rw [hX]; exact (D).zero_mem)
  exact ⟨⟨X.val, hY⟩, Subtype.ext rfl⟩

private def zeroSignFlagStage_radicalEmbedding :
    (O).parabolicData.radical.V →ₗ[ℂ] D := by
  let R := (O).parabolicData
  refine R.radicalEmbedding.codRestrict _ fun x ↦ ?_
  have hx : R.radicalEmbedding x ∈ LinearMap.range R.radicalEmbedding := ⟨x, rfl⟩
  rw [R.radical_range] at hx
  obtain ⟨Y, hY, he⟩ := Submodule.mem_map.mp hx
  have hy : lemma47OriginalSplitLeviProjection n c Y = 0 := hY
  have hm := (zeroSignFlagStage_projection_mem a c h Y).mp
    (by rw [hy]; exact (D).zero_mem)
  exact he ▸ hm

private theorem zeroSignFlagStage_trace_add (X : D) :
    let R := (O).parabolicData
    LinearMap.trace ℂ D (LieAlgebra.ad ℂ D X) =
      LinearMap.trace ℂ R.radical.V (R.radical.action (u X)) +
      LinearMap.trace ℂ S (LieAlgebra.ad ℂ S (b X)) := by
  intro R
  let i := zeroSignFlagStage_radicalEmbedding a c h
  have hi : Function.Injective i := by
    intro v v₁ hvw
    apply R.radical_injective
    exact congrArg (fun y : D ↦ y.val) hvw
  have hi₀ (v : R.radical.V) : b (i v) = 0 := by
    have hv : R.radicalEmbedding v ∈ LinearMap.range R.radicalEmbedding := ⟨v, rfl⟩
    rw [R.radical_range] at hv
    obtain ⟨Y, hY, hv⟩ := Submodule.mem_map.mp hv
    apply Subtype.ext
    change R.projection (u (i v)) = 0
    rw [show u (i v) = Y from Subtype.ext hv.symm]
    exact hY
  have hex : LinearMap.range i = LinearMap.ker (b).toLinearMap := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact hi₀ z
    · intro hv
      have hπ : R.projection (u v) = 0 := congrArg Subtype.val hv
      have hm : v.val ∈ LinearMap.range R.radicalEmbedding := by
        rw [R.radical_range]
        exact Submodule.mem_map.mpr ⟨u v, hπ, rfl⟩
      obtain ⟨z, hz⟩ := hm
      exact ⟨z, Subtype.ext hz⟩
  apply trace_of_split_exact i (b).toLinearMap (k).toLinearMap hi hex
  · exact congrArg LieHom.toLinearMap (zeroSignFlagStage_projection_inclusion a c h)
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (R.radical_action (u X) v).symm
  · exact LinearMap.ext fun Y ↦ (b).map_lie X Y

private theorem zeroSignFlagStage_halfDensity_add (X : D) :
    (N).halfDensity.differential X =
      (O).halfDensity.differential (u X) + (M).halfDensity.differential (b X) := by
  have hd := (N).halfTrace_eq_adjoint_of_projection_zero rfl X
  have hi := (M).halfTrace_eq_adjoint_of_projection_zero rfl (b X)
  have ho := (O).halfTrace (u X)
  have ht := congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) (zeroSignFlagStage_trace_add a c h X)
  rw [mul_add] at ht
  exact hd.trans (ht.trans (congrArg₂ (fun x y : ℂ ↦ x + y) ho.symm hi.symm))

/-- The additive splitting of the continuous parameter through a coarse
flag preserves the two inducing evaluations of normalized induction. -/
theorem zeroSignFlagStage_exists_iso_of_split_parameter (Z : PairModule.{0} T)
    (ν ν₀ : Module.Dual ℂ (Fin n → ℂ))
    (χ : PairCharacter (O).parabolicData.parabolicPair) (hχ : (χ.value : C) = 1)
    (hAdd : ∀ X : D, χ.differential (u X) + ν₀ (zeroSignFlagDiagonal a ha X) =
      ν (zeroSignFlagDiagonal a ha X)) :
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν₀
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    (O).StagedEvaluation (M) (P).preservesBracket hQ χ ξ Z (N)
      (zeroSignFlagParameter a ha ν) := by
  intro ξ hQ
  let j : L →ₗ⁅ℂ⁆ D' := LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n c)
  have hj : j.comp (Q).inclusion = (O).parabolicData.parabolicPair.inclusion := rfl
  have hja : (j.toLinearMap.rTensor C).comp (Q).adjoint.coact =
      (O).parabolicData.parabolicPair.adjoint.coact.comp j.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Module.Flat.rTensor_preserves_injective_linearMap (D').incl.toLinearMap Subtype.val_injective
    change (D').incl.toLinearMap.rTensor C (j.toLinearMap.rTensor C ((Q).adjoint.coact x)) = _
    exact (LinearMap.rTensor_comp_apply C (D').incl.toLinearMap j.toLinearMap
      ((Q).adjoint.coact x)).symm.trans
      ((LinearMap.congr_fun (lemma47SplitLeviPair_adjoint c) x).trans
        (LinearMap.congr_fun (lemma47SplitParabolicPair_adjoint c) (j x)).symm)
  let χs : Bool → PairCharacter (O).parabolicData.parabolicPair :=
    fun i ↦ if i then χ else (O).halfDensity
  let ζ := PairCharacter.finiteTrivialSum χs (fun i ↦ by cases i <;> first | exact hχ | rfl)
  have hζ (X : D') : ζ.differential X = (O).halfDensity.differential X + χ.differential X := by
    change (∑ i : Bool, (χs i).differential.toLinearMap) X = _
    simp [χs, add_comm]
    rfl
  let ψ := (OrdinaryInduction.trivialCompactScale _ ζ (fun t ↦ by
    calc
      _ = tangentFunctional C t (1 : C) := ζ.tangent t
      _ = 0 := by
        change Coalgebra.counit (R := ℂ) (t.val 1) = 0
        rw [t.val.map_one_eq_zero, map_zero]) (-1)).pullbackAlong j hj hja
  have hsection : (lemma47OriginalSplitLeviProjection n c).comp j = LieHom.id := by
    apply LieHom.ext
    intro v
    exact lemma47OriginalSplitLeviProjection_retraction n c v
  have hr := congrArg (fun t : A →ₐc[ℂ] B ↦ t.toCoalgHom.toLinearMap) hf
  have hdiag (z : D) : zeroSignFlagDiagonal a ha (k (b z)) = zeroSignFlagDiagonal a ha z := by
    funext i
    exact zeroPrincipalStage_projection_diagonal c (u z) (.inl i)
  have hparam (z : D) : (zeroSignFlagParameter a ha ν).differential z =
      χ.differential (u z) + ξ.differential (b z) := by
    have hi := (zeroSignFlagStageInnerCharacter_differential a c f hf ha ν₀ (b z)).trans
      (congrArg ν₀ (hdiag z))
    exact (hAdd z).symm.trans (congrArg (fun t : ℂ ↦ χ.differential (u z) + t) hi.symm)
  have hd (z : D) : (N).halfDensity.differential z + (zeroSignFlagParameter a ha ν).differential z =
      (O).halfDensity.differential (u z) + χ.differential (u z) +
        ((M).halfDensity.differential (b z) + ξ.differential (b z)) :=
    (congrArg₂ (fun x y : ℂ ↦ x + y)
      (zeroSignFlagStage_halfDensity_add a c f hf h z) (hparam z)).trans (add_add_add_comm _ _ _ _)
  have hdNil (z : D') (hz : lemma47OriginalSplitLeviProjection n c z = 0) :
      (O).halfDensity.differential z + χ.differential z = 0 := by
    obtain ⟨x, y, rfl⟩ := lemma47SplitLeviProjection_kernel_exists_bracket c z hz
    have hzero (s t : ℂ) : ⁅s, t⁆ = 0 := sub_eq_zero.mpr (mul_comm s t)
    exact (hζ _).symm.trans ((ζ.differential.map_lie x y).trans (hzero _ _))
  have hψd (x : L) : ψ.differential x =
      -((O).halfDensity.differential (j x) + χ.differential (j x)) :=
    (neg_one_mul (ζ.differential (j x))).trans (congrArg Neg.neg (hζ (j x)))
  have hIso := (O).stagedEvaluation_of_nested_parabolics (M) (P).preservesBracket hQ χ ξ Z (N)
    (zeroSignFlagParameter a ha ν) j hsection
    (lemma47SplitLeviPair_inclusion c) (lemma47SplitLeviPair_adjoint c)
    u (b) k rfl rfl rfl rfl (zeroSignFlagStage_radical_le a c h)
    hr hd hdNil ψ rfl hψd rfl rfl hχ
    (lemma47_original_parabolic_compact_tangent_span n c)
    (zeroSignStage_tangent_span c (D) (zeroSignFlagStage_le a c h)
      (lemma47_original_parabolic_compact_tangent_span n a))
  with_reducible assumption

include h in
/-- When the outer continuous parameter is zero, the entire split
differential is carried by the inner induction. -/
theorem zeroSignFlagStage_exists_iso (Z : PairModule.{0} T) (ν : Module.Dual ℂ (Fin n → ℂ)) :
    let χ := zeroSignFlagStageOuterCharacter c
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    (O).StagedEvaluation (M) (P).preservesBracket hQ χ ξ Z (N)
      (zeroSignFlagParameter a ha ν) :=
  zeroSignFlagStage_exists_iso_of_split_parameter a c f hf ha h Z ν ν
    (zeroSignFlagStageOuterCharacter c) rfl (fun X ↦ by
      change (0 : ℂ) * (O).halfDensity.differential (u X) + ν (zeroSignFlagDiagonal a ha X) = _
      rw [zero_mul, zero_add])

include h in
/-- For a continuous parameter constant on the signed blocks of the
coarse flag, the entire parameter belongs to the outer induction.
The inner induction has zero continuous parameter in every refinement. -/
theorem zeroSignFlagStage_exists_iso_of_coarse_parameter (Z : PairModule.{0} T)
    (φ : ℝ → ℂ) (hφ : ∀ x, φ (-x) = -φ x)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (hν : ∀ i, ν (Pi.single i 1) = φ (c i)) :
    let χ := zeroPrincipalStageParameter c φ
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha 0
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    (O).StagedEvaluation (M) (P).preservesBracket hQ χ ξ Z (N)
      (zeroSignFlagParameter a ha ν) := by
  intro χ ξ hQ
  apply zeroSignFlagStage_exists_iso_of_split_parameter a c f hf ha h Z ν 0 χ rfl
  intro X
  rw [LinearMap.zero_apply, add_zero]
  change (zeroPrincipalStageParameter c φ).differential (u X) = ν (zeroSignFlagDiagonal a ha X)
  rw [zeroPrincipalStageParameter_differential c φ hφ]
  let z := zeroSignFlagDiagonal a ha X
  change (∑ i, φ (c i) * z i) = ν z
  have hz : (∑ i, z i • Pi.single i (1 : ℂ)) = z := by
    funext j
    simp [Pi.single_apply]
  conv_rhs => rw [← hz]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hν, smul_eq_mul, mul_comm]

include h in
/-- For the moving grading the determinant twist belongs to the outer
induction, so the module inducing from the moving Levi is fixed. -/
theorem zeroSignFlagStage_exists_iso_of_moving_twist (Z : PairModule.{0} T)
    (ν : Module.Dual ℂ (Fin n → ℂ)) (E : Finset (Fin n))
    (hcE : ∀ i, c i = if i ∈ E then 1 else 0) (v : ℂ) :
    let χ := zeroPrincipalStageParameter c (fun x ↦ v * (x : ℂ))
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let μ := ν + v • zeroMovingLineDirection E
    (O).StagedEvaluation (M) (P).preservesBracket hQ χ ξ Z (N)
      (zeroSignFlagParameter a ha μ) := by
  intro χ ξ hQ μ
  apply zeroSignFlagStage_exists_iso_of_split_parameter a c f hf ha h Z μ ν χ rfl
  intro X
  have hodd (x : ℝ) : v * ((-x : ℝ) : ℂ) = -(v * (x : ℂ)) := by simp
  change (zeroPrincipalStageParameter c (fun x ↦ v * (x : ℂ))).differential (u X) +
    ν (zeroSignFlagDiagonal a ha X) = μ (zeroSignFlagDiagonal a ha X)
  rw [zeroPrincipalStageParameter_differential c _ hodd]
  let z := zeroSignFlagDiagonal a ha X
  change (∑ i, (v * (c i : ℂ)) * z i) + ν z = μ z
  have hE : (Finset.univ.filter fun i : Fin n ↦ i ∈ E) = E := by ext i; simp
  have hsum : (∑ i, (v * (c i : ℂ)) * z i) = v * ∑ i ∈ E, z i := by
    calc
      _ = ∑ i, if i ∈ E then v * z i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcE i]
        split <;> simp
      _ = _ := by rw [← Finset.sum_filter, hE, Finset.mul_sum]
  rw [hsum]
  change _ = ν z + v * zeroMovingLineDirection E z
  simp only [zeroMovingLineDirection, LinearMap.sum_apply, LinearMap.proj_apply]
  exact add_comm _ _


end Nested

end ClassicalFPP.SectionFour
