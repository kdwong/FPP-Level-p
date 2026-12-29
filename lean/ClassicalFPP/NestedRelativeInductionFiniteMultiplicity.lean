import SharedGK.Modules.Basic
import ClassicalFPP.DerivedZuckermanFiniteMultiplicity
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.NestedRelativeGradedMultiplicity
import ClassicalFPP.NestedRightInductionTopDegree
import ClassicalFPP.PairCoordinateAdjointTransport
import ClassicalFPP.BottomLayerGradingScalar
import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.SectionSixSplitRho
import ClassicalFPP.CartanCompactKillingForm

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.Comodule WithConv ClassicalFPP.Representations ClassicalFPP.RationalComodule
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct BigOperators

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "𝔸" => ℂ ⊗[ℝ] A₀
local notation "R" => N.relative
local notation:max "Y" n:arg Z:arg => ((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z

theorem relativeAmbient_adjoint_to_ambient :
    (Q₂.l.incl.toLinearMap.rTensor B₁).comp (R).ambientPair.adjoint.coact =
      Q₁.ambientPair.adjoint.coact.comp Q₂.l.incl.toLinearMap := by
  letI := (R).ambientPair.adjoint
  letI := N.fineOuterParabolicPair.adjoint
  letI := Q₁.ambientPair.adjoint
  let j := LieSubalgebra.inclusion Q₂.levi_le_parabolic
  let a : Hom ℂ B₁ Q₂.l Q₂.q := ⟨j.toLinearMap, N.outerSection_adjoint⟩
  let b : Hom ℂ B₁ Q₂.q 𝔤 := ⟨Q₂.q.incl.toLinearMap, N.fineOuterParabolic_adjoint⟩
  exact (b.comp a).map_coact

theorem outerLevi_inclusion_injective : Function.Injective Q₂.leviPair.inclusion := by
  intro t t' he
  have ha : Q₂.ambientPair.inclusion t = Q₂.ambientPair.inclusion t' :=
    (DFunLike.congr_fun Q₂.levi_inclusion t).symm.trans
      ((congrArg Q₂.l.incl he).trans (DFunLike.congr_fun Q₂.levi_inclusion t'))
  have ht (v : AlgebraicGroupLieAlgebra ℂ B₂) :
      Q₂.compactPairRestriction.tangent v = coordinateTangentMap Q₂.restriction v :=
    tangentFunctional_injective ((Q₂.compactPairRestriction.tangent_eq v).symm.trans
      (coordinateTangentMap_functional Q₂.restriction v).symm)
  rw [Q₂.compactPairRestriction.inclusion_eq, LieHom.comp_apply, LieHom.comp_apply, ht, ht] at ha
  exact coordinateTangentMap_injective_of_surjective Q₂.restriction Q₂.restriction_surjective
    (P.injective_inclusion ha)

private theorem outerLevi_inclusion_conjugateTangent :
    ∀ (p : WithConv (B₂ →ₐ[ℂ] ℂ)) (t : AlgebraicGroupLieAlgebra ℂ B₂),
      atPoint p.ofConv Q₂.leviPair.adjoint (Q₂.leviPair.inclusion t) =
        Q₂.leviPair.inclusion (conjugateTangent p t) :=
  GKCoordinates.subpair_inclusion_conjugateTangent Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    Q₂.levi_inclusion Q₂.levi_adjoint
    (Q₂.ambientPair.inclusion_conjugateTangent Q₂.ambient_preservesBracket
      Q₂.ambient_adjoint_differential (LieAlgebra.center_eq_bot («R» := ℂ) (L := 𝔤)))

/-- The fine compact tangent image inside the outer compact tangent image. -/
abbrev relativeCompactTangentImage (hB₂ : AlgebraicPointsSeparate B₂) :
    LieSubalgebra ℂ Q₂.leviPair.inclusion.range :=
  Q₂.leviPair.restrictedTangentImage hB₂ (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact

/-- The quotient of the outer by the fine compact tangent Lie algebra
in the actual relative parabolic. -/
abbrev relativeCompactTangentQuotient (hB₂ : AlgebraicPointsSeparate B₂) :=
  Q₂.leviPair.inclusion.range ⧸ (N.relativeCompactTangentImage hB₂).toSubmodule

private theorem relativeAmbient_inclusion_conjugateTangent :
    ∀ (p : WithConv (B₁ →ₐ[ℂ] ℂ)) (t : AlgebraicGroupLieAlgebra ℂ B₁),
      atPoint p.ofConv (R).ambientPair.adjoint ((R).ambientPair.inclusion t) =
        (R).ambientPair.inclusion (conjugateTangent p t) :=
  GKCoordinates.subpair_inclusion_conjugateTangent Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    (LieHom.ext N.relativeAmbient_inclusion_to_ambient) N.relativeAmbient_adjoint_to_ambient
    (Q₁.ambientPair.inclusion_conjugateTangent Q₁.ambient_preservesBracket
      Q₁.ambient_adjoint_differential (LieAlgebra.center_eq_bot («R» := ℂ) (L := 𝔤)))

private abbrev relativeCompactExteriorCoaction (hB₁ : AlgebraicPointsSeparate B₁)
    (hB₂ : AlgebraicPointsSeparate B₂) (n : ℕ) :
    TauCeti.Comodule ℂ B₁ (⋀[ℂ]^n (N.relativeCompactTangentQuotient hB₂)) :=
  Q₂.leviPair.compactTangentExteriorCoaction hB₂
    (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact hB₁
    N.relativeAmbient_inclusion_conjugateTangent n

/-- An exterior coefficient and a compact vector give a nonzero value
under a fine compact equivariant map to the normalized inducing module. -/
def HasRelativeCompactCoefficient (hB₁ : AlgebraicPointsSeparate B₁)
    (hB₂ : AlgebraicPointsSeparate B₂) (Z : Representations.{u} Q₁.leviPair)
    (σ : LeviCompactType B₂) {n : ℕ} (e : ⋀[ℂ]^n (N.relativeCompactTangentQuotient hB₂))
    (v : Fin σ.dim → ℂ) : Prop :=
  let E := ⋀[ℂ]^n (N.relativeCompactTangentQuotient hB₂)
  letI := N.relativeCompactExteriorCoaction hB₁ hB₂ n
  letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
  letI := tensor ℂ B₁ E (Fin σ.dim → ℂ)
  letI := ((R).normalizedInflationFunctor.obj Z).coaction
  ∃ q : Hom ℂ B₁ (E ⊗[ℂ] (Fin σ.dim → ℂ)) ((R).normalizedInflationFunctor.obj Z).V,
    q (e ⊗ₜ[ℂ] v) ≠ 0

/-- The fine tangent image is the intersection of the fine Levi and the
compact Lie algebra, considered inside the outer tangent image. -/
theorem mem_relativeCompactTangentImage_iff (hA : AlgebraicPointsSeparate 𝔸)
    (hB₂ : AlgebraicPointsSeparate B₂) (x : Q₂.leviPair.inclusion.range) :
    x ∈ N.relativeCompactTangentImage hB₂ ↔
      (x.val : 𝔤) ∈ Q₁.l.toSubmodule ⊓ P.k.toSubmodule := by
  let K := Q₂.leviPair.tangentImagePair hB₂ (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂))
  let M := coordinateRestrictedPair K (R).compact.coordinate
  have hi := Q₂.leviPair.tangentImagePair_restrict_inclusion hB₂
    (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact
  have he (t : AlgebraicGroupLieAlgebra ℂ B₁) :
      ((M.inclusion t).val : 𝔤) = Q₁.l.incl (Q₁.leviPair.inclusion t) :=
    (congrArg Q₂.l.incl (DFunLike.congr_fun hi t)).trans
      ((N.relativeAmbient_inclusion_to_ambient t).trans (DFunLike.congr_fun Q₁.levi_inclusion t).symm)
  change x ∈ M.inclusion.range ↔ _
  rw [← parabolic_compactLevi_inclusion_range Q₁ hA]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (he t).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, Subtype.ext ((show Function.Injective Q₂.l.incl from Subtype.val_injective) ?_)⟩
    exact (he t).trans ht

/-- The fine grading acting on the actual relative compact tangent quotient. -/
abbrev relativeCompactTangentQuotientGrading (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) : Module.End ℂ (N.relativeCompactTangentQuotient hB₂) :=
  Q₂.leviPair.compactTangentQuotientGrading hB₂
    (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact t

/-- An operator commuting with the grading element preserves each of
its eigenspaces, and hence acts by a scalar on any eigenline. -/
private theorem scalar_on_eigenline_of_commuting
    {𝔞 E : Type*} [LieRing 𝔞] [LieAlgebra ℂ 𝔞] [AddCommGroup E] [Module ℂ E]
    (d : 𝔞 →ₗ⁅ℂ⁆ Module.End ℂ E) (t x : 𝔞) (h : ⁅t, x⁆ = 0)
    (s : ℂ) (e : E) (he : d t e = s • e) (hline : (d t).eigenspace s = ℂ ∙ e) :
    ∃ c : ℂ, d x e = c • e := by
  have hx : Commute (d t) (d x) :=
    commute_iff_lie_eq.mpr ((d.map_lie t x).symm.trans ((congrArg d h).trans d.map_zero))
  have hm : d x e ∈ (d t).eigenspace s :=
    Module.End.mapsTo_genEigenspace_of_comm hx s 1
      (show e ∈ (d t).eigenspace s from Module.End.mem_eigenspace_iff.mpr he)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline ▸ hm : d x e ∈ ℂ ∙ e)
  exact ⟨c, hc.symm⟩

set_option maxHeartbeats 850000 in
/-- Evaluation on the positive exterior line intertwines the fine compact
Lie algebra actions up to the scalar action on the exterior line. -/
theorem exists_relativeCompactCoefficient_linearMap
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (Z : Representations.{u} Q₁.leviPair) (σ : LeviCompactType B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}
    (b : Module.Basis ι ℂ (N.relativeCompactTangentQuotient hB₂))
    (w : ι → ℂ)
    (hw : ∀ i, N.relativeCompactTangentQuotientGrading hB₂ t (b i) = w i • b i)
    (hzero : ∀ i, (w i).re ≠ 0)
    (S : Set.powersetCard ι n) (hS : S.val = Finset.univ.filter (fun i ↦ 0 < (w i).re))
    (v : Fin σ.dim → ℂ)
    (hq : N.HasRelativeCompactCoefficient hB₁ hB₂ Z σ (b.exteriorPower n S) v) :
    let Zₚ := (R).normalizedInflationFunctor.obj Z
    letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
    ∃ f : (Fin σ.dim → ℂ) →ₗ[ℂ] Zₚ.V, f v ≠ 0 ∧
      (∀ x : AlgebraicGroupLieAlgebra ℂ B₁, ∃ c : ℂ, ∀ y,
        Zₚ.action ((R).parabolicPair.inclusion x) (f y) =
          c • f y + f (RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) x y)) ∧
      ∀ (x : AlgebraicGroupLieAlgebra ℂ B₁) (wₓ : ι → ℂ),
        (∀ i, N.relativeCompactTangentQuotientGrading hB₂ x (b i) = wₓ i • b i) →
        ∀ y, Zₚ.action ((R).parabolicPair.inclusion x) (f y) =
          (∑ i ∈ S.val, wₓ i) • f y +
            f (RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) x y) := by
  let E := ⋀[ℂ]^n (N.relativeCompactTangentQuotient hB₂)
  let V := Fin σ.dim → ℂ
  let Zₚ := (R).normalizedInflationFunctor.obj Z
  let _ := N.relativeCompactExteriorCoaction hB₁ hB₂ n
  let _ := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
  let _ := tensor ℂ B₁ E V
  let _ := Zₚ.coaction
  let d := RationalComodule.lieAction (B := B₁) E
  let e := b.exteriorPower n S
  let s := ∑ i ∈ S.val, w i
  have hcent (x : AlgebraicGroupLieAlgebra ℂ B₁) : ⁅t, x⁆ = 0 := by
    apply outerLevi_inclusion_injective (Q₂ := Q₁)
    rw [LieHom.map_lie, ht, map_zero]
    exact Subtype.ext (Q₁.grading_centralizes_levi (Q₁.leviPair.inclusion x))
  have hij : Q₂.l.incl.comp (R).ambientPair.inclusion = Q₁.ambientPair.inclusion :=
    LieHom.ext N.relativeAmbient_inclusion_to_ambient
  have hd := GKCoordinates.subpair_adjoint_differential Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    hij N.relativeAmbient_adjoint_to_ambient Q₁.ambient_adjoint_differential
  have hdt (x : AlgebraicGroupLieAlgebra ℂ B₁) :
      d x = LieCochain.exteriorAction (N.relativeCompactTangentQuotientGrading hB₂ x) n :=
    Q₂.leviPair.compactTangentExteriorCoaction_lieAction hB₂
      (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact hB₁ (R).ambient_bracket hd
      N.relativeAmbient_inclusion_conjugateTangent n x
  have he : d t e = s • e :=
    (LinearMap.congr_fun (hdt t) e).trans (LieCochain.exteriorAction_eigenbasis _ b w hw n S)
  have hline : (d t).eigenspace s = ℂ ∙ e :=
    (congrArg (fun A : Module.End ℂ E ↦ A.eigenspace s) (hdt t)).trans
      (LieCochain.exteriorAction_eigenspace_eq_pos_span _ b w hw S hzero hS)
  obtain ⟨q, hqv⟩ := hq
  let f := q.toLinearMap.comp (TensorProduct.mk ℂ E V e)
  have hact (x : AlgebraicGroupLieAlgebra ℂ B₁) (c : ℂ) (hc : d x e = c • e) (y : V) :
      Zₚ.action ((R).parabolicPair.inclusion x) (f y) =
        c • f y + f (RationalComodule.lieAction (B := B₁) V x y) := by
    let z := RationalComodule.lieAction (B := B₁) V x y
    have hleft : q (d x e ⊗ₜ[ℂ] y) = c • f y :=
      (congrArg (fun u : E ↦ q (u ⊗ₜ[ℂ] y)) hc).trans
        ((congrArg q (TensorProduct.smul_tmul' («R» := ℂ) c e y).symm).trans
          (map_smul q c (e ⊗ₜ[ℂ] y)))
    have hh := RationalComodule.differential_natural x q (e ⊗ₜ[ℂ] y)
    have htens := RationalComodule.differential_tensor x e y
    exact (LinearMap.congr_fun (Zₚ.differential x) (f y)).trans (hh.trans
      ((congrArg q htens).trans ((map_add q (d x e ⊗ₜ[ℂ] y) (e ⊗ₜ[ℂ] z)).trans
        (congrArg (fun a ↦ a + f z) hleft))))
  refine ⟨f, hqv, ?_, ?_⟩
  · intro x
    have hscalar := scalar_on_eigenline_of_commuting d t x (hcent x) s e he hline
    exact hscalar.elim fun c hc ↦ ⟨c, hact x c hc⟩
  · intro x u hu y
    apply hact x
    exact (LinearMap.congr_fun (hdt x) e).trans (LieCochain.exteriorAction_eigenbasis _ b u hu n S)

private abbrev relativeCompactPair (hB₂ : AlgebraicPointsSeparate B₂) :=
  coordinateRestrictedPair
    (Q₂.leviPair.tangentImagePair hB₂ (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)))
    (R).compact.coordinate

local notation "K" => Q₂.leviPair.inclusion.range
local notation "jK" => Q₂.l.incl.toLinearMap.comp (K).incl.toLinearMap

/-- Membership in the outer compact tangent image is compactness of
the same vector in the full ambient Lie algebra. -/
theorem mem_outerCompactTangent_iff (hA : AlgebraicPointsSeparate 𝔸) (x : Q₂.l) :
    x ∈ K ↔ (x : 𝔤) ∈ P.k := by
  have hr := parabolic_compactLevi_inclusion_range Q₂ hA
  constructor
  · rintro ⟨t, rfl⟩
    have hm := LinearMap.mem_range_self (Q₂.l.incl.toLinearMap.comp Q₂.leviPair.inclusion.toLinearMap) t
    rw [hr] at hm
    exact hm.2
  · intro hx
    have hm : (x : 𝔤) ∈ Q₂.l.toSubmodule ⊓ P.k.toSubmodule := ⟨x.property, hx⟩
    rw [← hr] at hm
    obtain ⟨t, ht⟩ := hm
    exact ⟨t, (show Function.Injective Q₂.l.incl from Subtype.val_injective) ht⟩

/-- The grading on the outer compact tangent before passing to the quotient. -/
abbrev relativeCompactTangentGrading (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) : Module.End ℂ K :=
  LieAlgebra.ad ℂ K ((N.relativeCompactPair hB₂).inclusion t)

private theorem relativeCompactTangentGrading_intertwines (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (x : K) :
    jK (N.relativeCompactTangentGrading hB₂ t x) = Q₁.gradingAction (jK x) := by
  have hi := Q₂.leviPair.tangentImagePair_restrict_inclusion hB₂
    (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact
  have h : jK ((N.relativeCompactPair hB₂).inclusion t) = (Q₁.grading : 𝔤) := by
    exact (congrArg Q₂.l.incl (DFunLike.congr_fun hi t)).trans
      ((N.relativeAmbient_inclusion_to_ambient t).trans
        ((DFunLike.congr_fun Q₁.levi_inclusion t).symm.trans (congrArg Q₁.l.incl ht)))
  change ⁅jK ((N.relativeCompactPair hB₂).inclusion t), jK x⁆ = _
  rw [h]
  rfl

/-- The fine adjoint grading is diagonalizable on the outer compact
tangent, with spectral parts obtained by intersection in the ambient algebra. -/
theorem relativeCompactTangentGrading_spectralParts (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi) :
    let A := N.relativeCompactTangentGrading hB₂ t
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      ∀ S : Set ℂ, (⨆ z ∈ S, A.eigenspace z) = (Q₁.gradingPart S).comap jK := by
  let A := N.relativeCompactTangentGrading hB₂ t
  have hAmb : Q₁.gradingAction.IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := Q₁.C.h) Q₁.grading.property
  have hi : Function.Injective jK := (show Function.Injective Q₂.l.incl from Subtype.val_injective).comp (show Function.Injective (K).incl from Subtype.val_injective)
  have h := N.relativeCompactTangentGrading_intertwines hB₂ t ht
  have hA := LieCochain.spanning_eigenspaces_of_injective_intertwiner A Q₁.gradingAction jK hi h hAmb
  exact ⟨hA, LieCochain.spectralPart_eq_comap_of_injective A Q₁.gradingAction jK hi h hA⟩

private theorem relativeCompactTangentImage_eq_zeroSpectralPart
    (hA : AlgebraicPointsSeparate 𝔸) (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi) :
    (N.relativeCompactTangentImage hB₂).toSubmodule =
      ⨆ z ∈ {z : ℂ | z.re = 0}, (N.relativeCompactTangentGrading hB₂ t).eigenspace z := by
  rw [(N.relativeCompactTangentGrading_spectralParts hB₂ t ht).2, ← Q₁.levi_eq_gradingPart]
  ext x
  change x ∈ N.relativeCompactTangentImage hB₂ ↔ (x.val : 𝔤) ∈ Q₁.l
  rw [N.mem_relativeCompactTangentImage_iff hA hB₂]
  have hx : (x.val : 𝔤) ∈ P.k := (mem_outerCompactTangent_iff hA x.val).mp x.property
  exact ⟨fun hx₀ ↦ hx₀.1, fun hx₀ ↦ ⟨hx₀, hx⟩⟩

/-- An eigenbasis of the actual compact quotient has sum of positive
real weights given by the trace on the positive relative compact tangent. -/
theorem relativeCompactTangentQuotient_eigenbasis_trace
    (hA : AlgebraicPointsSeparate 𝔸) (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi) :
    ∃ (I : Type u) (fI : Fintype I) (b : Module.Basis I ℂ (N.relativeCompactTangentQuotient hB₂))
      (w : I → ℂ),
      (∀ i, N.relativeCompactTangentQuotientGrading hB₂ t (b i) = w i • b i) ∧
      (letI := fI
       (∑ i, max 0 (w i).re) = (LinearMap.trace ℂ _
         (LieCochain.spectralPartAction (N.relativeCompactTangentGrading hB₂ t)
           {z : ℂ | 0 < z.re})).re) := by
  let A := N.relativeCompactTangentGrading hB₂ t
  let L := (N.relativeCompactTangentImage hB₂).toSubmodule
  let B := N.relativeCompactTangentQuotientGrading hB₂ t
  have hTop := (N.relativeCompactTangentGrading_spectralParts hB₂ t ht).1
  have hL : L = ⨆ z ∈ {z : ℂ | z.re = 0}, A.eigenspace z := by
    exact N.relativeCompactTangentImage_eq_zeroSpectralPart hA hB₂ t ht
  exact LieCochain.exists_quotient_eigenbasis_with_positive_trace A hTop L hL B (fun _ ↦ rfl)

/-- The vectors in the actual relative radical whose image is compact. -/
abbrev relativeCompactRadicalCoefficient : Submodule ℂ (R).radical.V :=
  (K).toSubmodule.comap (R).radicalEmbedding

private theorem relativeCompactPair_inclusion_eq_parabolic (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) :
    ((N.relativeCompactPair hB₂).inclusion t : Q₂.l) =
      ((R).parabolicPair.inclusion t : Q₂.l) := by
  have hi := Q₂.leviPair.tangentImagePair_restrict_inclusion hB₂
    (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact
  exact (DFunLike.congr_fun hi t).trans (DFunLike.congr_fun (R).parabolic_inclusion t).symm

/-- The original relative radical action restricts to its compact summand. -/
def relativeCompactRadicalAction (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) : Module.End ℂ (N.relativeCompactRadicalCoefficient) :=
  ((R).radical.action ((R).parabolicPair.inclusion t)).restrict (by
    intro v hv
    change (R).radicalEmbedding ((R).radical.action ((R).parabolicPair.inclusion t) v) ∈ K
    rw [(R).radical_action, ← N.relativeCompactPair_inclusion_eq_parabolic hB₂ t]
    exact (K).lie_mem ((N.relativeCompactPair hB₂).inclusion t).property hv)

/-- The positive part of the fine grading on the outer compact tangent
is the compact relative radical. The identification intertwines every
fine tangent action. -/
private theorem exists_relativeCompactRadicalEquiv_positiveTangent (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi) :
    let U := ⨆ z ∈ {z : ℂ | 0 < z.re}, (N.relativeCompactTangentGrading hB₂ t).eigenspace z
    ∃ e : N.relativeCompactRadicalCoefficient ≃ₗ[ℂ] U,
      ∀ t' x, (e (N.relativeCompactRadicalAction hB₂ t' x) : K) =
        N.relativeCompactTangentGrading hB₂ t' (e x : K) := by
  let A := N.relativeCompactTangentGrading hB₂ t
  let U : Submodule ℂ K := ⨆ z ∈ {z : ℂ | 0 < z.re}, A.eigenspace z
  let C := N.relativeCompactRadicalCoefficient
  let jR := Q₂.l.incl.toLinearMap.comp (R).radicalEmbedding
  have hU : U = Q₁.u.toSubmodule.comap jK :=
    ((N.relativeCompactTangentGrading_spectralParts hB₂ t ht).2 _).trans
      (congrArg (fun S : Submodule ℂ 𝔤 ↦ S.comap jK) Q₁.radical_eq_gradingPart.symm)
  let k : C →ₗ[ℂ] K := ((R).radicalEmbedding.comp C.subtype).codRestrict (K).toSubmodule
    (fun x ↦ x.property)
  let f : C →ₗ[ℂ] U := k.codRestrict U (fun x ↦ by
    rw [hU]
    change jR x.val ∈ Q₁.u.toSubmodule
    have h := LinearMap.mem_range_self jR x.val
    change jR x.val ∈ (Q₂.l.incl.toLinearMap.comp (R).radicalEmbedding).range at h
    rw [N.radical_eq] at h
    exact h.1)
  have hfi : Function.Injective f := fun x y h ↦ Subtype.ext
    ((R).radical_injective (congrArg (fun v : U ↦ v.val.val) h))
  have hfs : Function.Surjective f := by
    intro x
    have hx : jK x.val ∈ Q₁.u.toSubmodule := hU.le x.property
    have hr : jK x.val ∈ jR.range := by
      change jK x.val ∈ (Q₂.l.incl.toLinearMap.comp (R).radicalEmbedding).range
      rw [N.radical_eq]
      exact ⟨hx, x.val.val.property⟩
    obtain ⟨v, hv⟩ := hr
    have he : (R).radicalEmbedding v = x.val.val := (show Function.Injective Q₂.l.incl from Subtype.val_injective) hv
    have hvc : v ∈ C := by
      change (R).radicalEmbedding v ∈ K
      rw [he]
      exact x.val.property
    exact ⟨⟨v, hvc⟩, Subtype.ext (Subtype.ext he)⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hfi, hfs⟩, fun t' x ↦ ?_⟩
  apply Subtype.ext
  change (R).radicalEmbedding ((R).radical.action ((R).parabolicPair.inclusion t') x.val) =
    ⁅((N.relativeCompactPair hB₂).inclusion t' : Q₂.l), (R).radicalEmbedding x.val⁆
  rw [(R).radical_action, N.relativeCompactPair_inclusion_eq_parabolic hB₂ t']

set_option maxHeartbeats 1500000 in
/-- The trace of the positive compact tangent grading agrees with the
trace of the original relative radical action on its compact summand. -/
theorem relativeCompactTangentGrading_trace_eq_radicalTrace (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi) :
    LinearMap.trace ℂ _ (LieCochain.spectralPartAction (N.relativeCompactTangentGrading hB₂ t)
      {z : ℂ | 0 < z.re}) =
      LinearMap.trace ℂ _ (N.relativeCompactRadicalAction hB₂ t) := by
  have hEquiv := N.exists_relativeCompactRadicalEquiv_positiveTangent hB₂ t ht
  obtain ⟨e, he⟩ := hEquiv
  have hconj : e.conj (N.relativeCompactRadicalAction hB₂ t) =
      LieCochain.spectralPartAction (N.relativeCompactTangentGrading hB₂ t) {z : ℂ | 0 < z.re} := by
    apply LinearMap.ext
    intro x
    have h := he t (e.symm x)
    rw [e.apply_symm_apply] at h
    exact Subtype.ext h
  exact (congrArg (LinearMap.trace ℂ _) hconj.symm).trans
    (LinearMap.trace_conj' (N.relativeCompactRadicalAction hB₂ t) e)

set_option maxHeartbeats 1300000 in
/-- The actual relative compact tangent quotient admits a simultaneous
eigenbasis for fine tangent directions in the outer Levi Cartan. Each
basis weight has nonzero real part in the direction of the fine grading.
The sum over positive fine degrees computes the compact radical trace
in each direction. -/
theorem exists_relativeCompactTangentQuotient_jointEigenbasis
    (hA : AlgebraicPointsSeparate 𝔸) (hB₂ : AlgebraicPointsSeparate B₂)
    {A : Type*} (t : A → AlgebraicGroupLieAlgebra ℂ B₁) (T : A → Q₂.leviCartan)
    (hT : ∀ a, (T a : Q₂.l) = (R).ambientPair.inclusion (t a))
    (a₀ : A) (ht : Q₁.leviPair.inclusion (t a₀) = Q₁.gradingInLevi) :
    ∃ (I : Type u) (fI : Fintype I) (b : Module.Basis I ℂ (N.relativeCompactTangentQuotient hB₂))
      (w : A → I → ℂ),
      letI := fI
      (∀ a i, N.relativeCompactTangentQuotientGrading hB₂ (t a) (b i) = w a i • b i) ∧
        (∀ i, (w a₀ i).re ≠ 0) ∧
        (∀ a, N.PreservesRelativeGradingSigns (T a : Q₂.l) → ∀ i,
          (0 < (w a₀ i).re → 0 ≤ (w a i).re) ∧ ((w a₀ i).re < 0 → (w a i).re ≤ 0)) ∧
        (∀ a, (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < (w a₀ i).re), w a i) =
          LinearMap.trace ℂ _ (N.relativeCompactRadicalAction hB₂ (t a))) ∧
        ∀ ε, N.HasRelativeGradingGap ε → ∀ i, ε ≤ (w a₀ i).re ∨ (w a₀ i).re ≤ -ε := by
  classical
  let M := N.relativeCompactPair hB₂
  let j := Q₂.l.incl.comp (K).incl
  let f := fun a ↦ N.relativeCompactTangentGrading hB₂ (t a)
  let g := fun a ↦ N.relativeCompactTangentQuotientGrading hB₂ (t a)
  let L := (N.relativeCompactTangentImage hB₂).toSubmodule
  let H : A → Q₂.C.h := fun a ↦ ⟨(T a : Q₂.l), (T a).property⟩
  have hj : Function.Injective j := (show Function.Injective Q₂.l.incl from Subtype.val_injective).comp (show Function.Injective (K).incl from Subtype.val_injective)
  letI : FiniteDimensional ℂ K := FiniteDimensional.of_injective j.toLinearMap hj
  have hH (a : A) : j (M.inclusion (t a)) = (H a : 𝔤) := by
    change Q₂.l.incl ((K).incl (M.inclusion (t a))) = Q₂.l.incl (T a : Q₂.l)
    rw [hT a]
    exact congrArg Q₂.l.incl (DFunLike.congr_fun
      (Q₂.leviPair.tangentImagePair_restrict_inclusion hB₂
        (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact) (t a))
  have hss (a : A) : (f a).IsSemisimple := by
    apply LieCochain.isSemisimple_of_injective_intertwiner (f a)
      (LieAlgebra.ad ℂ 𝔤 (H a : 𝔤)) j.toLinearMap hj
    · intro x
      change j ⁅M.inclusion (t a), x⁆ = ⁅(H a : 𝔤), j x⁆
      rw [LieHom.map_lie, hH a]
    · exact IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := Q₂.C.h) (H a).property
  have hcomm : Pairwise fun a b ↦ Commute (f a) (f b) := by
    intro a b _
    change Commute (LieAlgebra.ad ℂ K (M.inclusion (t a))) (LieAlgebra.ad ℂ K (M.inclusion (t b)))
    rw [commute_iff_lie_eq, ← LieHom.map_lie]
    have hab : ⁅M.inclusion (t a), M.inclusion (t b)⁆ = 0 := by
      apply hj
      rw [LieHom.map_lie, hH a, hH b, map_zero]
      exact congrArg Subtype.val (trivial_lie_zero Q₂.C.h Q₂.C.h (H a) (H b))
    rw [hab, map_zero]
  have hEigen := LieCochain.exists_jointEigenbasis_of_surjective_intertwiner
    f g L.mkQ L.mkQ_surjective (fun _ _ ↦ rfl) hcomm (fun a ↦ (hss a).iSup_eigenspace_eq_top)
  obtain ⟨I, b, w, hb, hlift⟩ := hEigen
  choose x hqx hx using hlift
  have hL : L = ⨆ z ∈ {z : ℂ | z.re = 0}, (f a₀).eigenspace z :=
    N.relativeCompactTangentImage_eq_zeroSpectralPart hA hB₂ (t a₀) ht
  let fI := FiniteDimensional.fintypeBasisIndex b
  letI := fI
  have hzero (i : I) : (w a₀ i).re ≠ 0 := by
    intro hzero
    have hxL : x i ∈ L := by
      rw [hL]
      exact Submodule.mem_iSup_of_mem (w a₀ i)
        (Submodule.mem_iSup_of_mem hzero (Module.End.mem_eigenspace_iff.mpr (hx i a₀)))
    exact b.ne_zero i ((hqx i).symm.trans ((Submodule.Quotient.mk_eq_zero L).mpr hxL))
  have hroot (i : I) (a : A) :
      ⁅(T a : Q₂.l), (x i : Q₂.l)⁆ = w a i • (x i : Q₂.l) := by
    have hval : ((M.inclusion (t a) : K) : Q₂.l) = (T a : Q₂.l) := by
      apply Subtype.ext
      exact hH a
    rw [← hval]
    exact congrArg Subtype.val (hx i a)
  have hne (i : I) : (x i : Q₂.l) ≠ 0 := by
    intro hz
    apply b.ne_zero i
    rw [← hqx i, show x i = 0 from Subtype.ext hz, map_zero]
  have hgrade : (T a₀ : Q₂.l) = (nestedRelativeGrading N : Q₂.l) :=
    (hT a₀).trans (N.relativeAmbient_inclusion_grading (t a₀) ht)
  refine ⟨I, fI, b, w, hb, hzero, ?_, ?_, fun ε hgap i ↦
    (hgap (x i : Q₂.l) (hne i) (w a₀ i) (hgrade ▸ hroot i a₀)).resolve_left (hzero i)⟩
  · intro a ha i
    exact ha (x i : Q₂.l) (hne i) _ _ (hgrade ▸ hroot i a₀) (hroot i a)
  let S : Set ℂ := {z | 0 < z.re}
  let U : Submodule ℂ K := ⨆ z ∈ S, (f a₀).eigenspace z
  have hd : Disjoint U L := by
    rw [hL]
    exact (f a₀).eigenspaces_iSupIndep.disjoint_biSup_biSup
      (Set.disjoint_left.mpr fun _ hp hzero ↦ (ne_of_gt hp) hzero)
  have hqinj : Function.Injective (L.mkQ.comp U.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    change L.mkQ v.val = 0 at hv
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext
      (Submodule.disjoint_def.mp hd _ v.property ((Submodule.Quotient.mk_eq_zero L).mp hv)))
  have hLiftedBasis := LieCochain.exists_spectralPart_basis_of_lifted_eigenbasis
    (f a₀) (g a₀) L.mkQ S (fun _ ↦ rfl) hqinj b (w a₀) x (hb a₀) hqx (fun i ↦ hx i a₀)
  obtain ⟨c, hc⟩ := hLiftedBasis
  have hEquiv := N.exists_relativeCompactRadicalEquiv_positiveTangent hB₂ (t a₀) ht
  obtain ⟨e, he⟩ := hEquiv
  let c' := c.map e.symm
  intro a
  have hc' (i : {i // w a₀ i ∈ S}) : N.relativeCompactRadicalAction hB₂ (t a) (c' i) =
      w a i.val • c' i := by
    apply e.injective
    apply Subtype.ext
    rw [he, map_smul]
    change f a ((e (e.symm (c i)) : U) : K) = w a i.val • ((e (e.symm (c i)) : U) : K)
    rw [e.apply_symm_apply, hc]
    exact hx i.val a
  rw [LieCochain.trace_eq_sum_of_eigenbasis _ c' (fun i ↦ w a i.val) hc']
  exact Finset.sum_subtype _ (fun i ↦ by simp [S]) (w a)

local notation "jR" => Q₂.l.incl.toLinearMap.comp (R).radicalEmbedding
local notation "θ" => complexificationLieEquiv P.theta

/-- The noncompact summand of the actual relative radical. -/
abbrev relativeNoncompactRadicalCoefficient : Submodule ℂ (R).radical.V :=
  P.p.comap jR

theorem noncompact_of_complexificationTheta_neg {x : 𝔤} (hx : θ x = -x) : x ∈ P.p := by
  have h : x ∈ P.k.toSubmodule ⊔ P.p := by
    rw [P.isCompl_k_p.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add, P.complexificationTheta_fixed ha, P.complexificationTheta_neg hb] at hx
  have ha₂ : (2 : ℂ) • a = 0 := calc
    _ = (a + -b) + (a + b) := by rw [two_smul]; abel
    _ = 0 := by rw [hx, neg_add_cancel]
  have ha₀ : a = 0 := (smul_eq_zero.mp ha₂).resolve_left (by norm_num)
  simpa only [ha₀, zero_add] using hb

/-- The compact and noncompact summands of the actual relative radical
are complementary. -/
theorem isCompl_relativeRadical_compact_noncompact (hA : AlgebraicPointsSeparate 𝔸) :
    IsCompl N.relativeCompactRadicalCoefficient N.relativeNoncompactRadicalCoefficient := by
  let C := N.relativeCompactRadicalCoefficient
  let D := N.relativeNoncompactRadicalCoefficient
  have hj : Function.Injective jR := (show Function.Injective Q₂.l.incl from Subtype.val_injective).comp (R).radical_injective
  have hc (v : (R).radical.V) : v ∈ C ↔ jR v ∈ P.k :=
    mem_outerCompactTangent_iff hA ((R).radicalEmbedding v)
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
  · intro v hvC hvD
    apply hj
    rw [map_zero]
    exact Submodule.disjoint_def.mp P.isCompl_k_p.disjoint _ ((hc v).mp hvC) hvD
  · intro v _
    have hv : jR v ∈ (jR).range := LinearMap.mem_range_self _ _
    have ht : θ (jR v) ∈ (jR).range := by
      rw [N.radical_eq] at hv ⊢
      exact ⟨SectionSix.parabolic_complexTheta_radical Q₁ hv.1,
        SectionSix.parabolic_complexTheta_levi Q₂ hv.2⟩
    have hs : jR v ∈ P.k.toSubmodule ⊔ P.p := by
      rw [P.isCompl_k_p.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hs
    have hθ : θ (jR v) = a + -b := by
      rw [← hab, map_add, P.complexificationTheta_fixed ha, P.complexificationTheta_neg hb]
    have ha₂ : (2 : ℂ) • a = jR v + θ (jR v) := by rw [hθ, ← hab, two_smul]; abel
    have hb₂ : (2 : ℂ) • b = jR v - θ (jR v) := by rw [hθ, ← hab, two_smul]; abel
    have haR : a ∈ (jR).range := by
      have h := (jR).range.smul_mem (2 : ℂ)⁻¹ ((jR).range.add_mem hv ht)
      rwa [← ha₂, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h
    have hbR : b ∈ (jR).range := by
      have h := (jR).range.smul_mem (2 : ℂ)⁻¹ ((jR).range.sub_mem hv ht)
      rwa [← hb₂, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h
    obtain ⟨v₁, rfl⟩ := haR
    obtain ⟨v₂, rfl⟩ := hbR
    exact Submodule.mem_sup.mpr ⟨v₁, (hc v₁).mpr ha, v₂, hb, hj ((map_add _ _ _).trans hab)⟩

/-- The original relative radical action of a compact tangent vector
preserves the noncompact summand. -/
def relativeNoncompactRadicalAction (hA : AlgebraicPointsSeparate 𝔸)
    (hB₂ : AlgebraicPointsSeparate B₂) (t : AlgebraicGroupLieAlgebra ℂ B₁) :
    Module.End ℂ (N.relativeNoncompactRadicalCoefficient) :=
  ((R).radical.action ((R).parabolicPair.inclusion t)).restrict (by
    intro v hv
    change jR v ∈ P.p at hv
    change Q₂.l.incl ((R).radicalEmbedding ((R).radical.action ((R).parabolicPair.inclusion t) v)) ∈ P.p
    rw [(R).radical_action, LieHom.map_lie]
    apply noncompact_of_complexificationTheta_neg
    have ht : (((R).parabolicPair.inclusion t : Q₂.l) : 𝔤) ∈ P.k := by
      rw [← N.relativeCompactPair_inclusion_eq_parabolic hB₂ t]
      exact (mem_outerCompactTangent_iff hA _).mp ((N.relativeCompactPair hB₂).inclusion t).property
    have h₁ : θ (Q₂.l.incl ((R).parabolicPair.inclusion t : Q₂.l)) =
        Q₂.l.incl ((R).parabolicPair.inclusion t : Q₂.l) := P.complexificationTheta_fixed ht
    have h₂ : θ (Q₂.l.incl ((R).radicalEmbedding v)) =
        -Q₂.l.incl ((R).radicalEmbedding v) := P.complexificationTheta_neg hv
    rw [LieEquiv.map_lie, h₁, h₂, lie_neg])

set_option maxHeartbeats 1600000 in
/-- The differential of the relative determinant is the sum of the
traces on the compact and noncompact relative radical summands. -/
theorem relativeDeterminant_differential_eq_compact_add_noncompact
    (hA : AlgebraicPointsSeparate 𝔸) (hB₂ : AlgebraicPointsSeparate B₂)
    (t : AlgebraicGroupLieAlgebra ℂ B₁) :
    (R).determinant.differential ((R).parabolicPair.inclusion t) =
      LinearMap.trace ℂ _ (N.relativeCompactRadicalAction hB₂ t) +
        LinearMap.trace ℂ _ (N.relativeNoncompactRadicalAction hA hB₂ t) := by
  let C := N.relativeCompactRadicalCoefficient
  let D := N.relativeNoncompactRadicalCoefficient
  let e := Submodule.prodEquivOfIsCompl C D (N.isCompl_relativeRadical_compact_noncompact hA)
  let a := (R).radical.action ((R).parabolicPair.inclusion t)
  let aC := N.relativeCompactRadicalAction hB₂ t
  let aD := N.relativeNoncompactRadicalAction hA hB₂ t
  have he : e.conj (LinearMap.prodMap aC aD) = a := by
    apply LinearMap.ext
    intro v
    have h (p : C × D) : e (LinearMap.prodMap aC aD p) = a (e p) :=
      (map_add a p.1.val p.2.val).symm
    exact (h (e.symm v)).trans (congrArg a (e.apply_symm_apply v))
  have hdet : (R).determinant.differential ((R).parabolicPair.inclusion t) =
      LinearMap.trace ℂ _ a := by
    exact pairDeterminantCharacter_one_apply (R).radical ((R).parabolicPair.inclusion t)
  exact hdet.trans ((congrArg (LinearMap.trace ℂ _) he.symm).trans
    ((LinearMap.trace_conj' (LinearMap.prodMap aC aD) e).trans (LinearMap.trace_prodMap' aC aD)))

/-- In relative right induction, a nonzero compact multiplicity forces
the normalized fine scalar to be at most the sum of the maximum
compact weight and the sum of positive quotient grading weights. -/
theorem relativeRightInduction_compact_grading_bound
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (hred₁ : IsLinearlyReductive.{u} B₁) (hred₂ : IsLinearlyReductive.{u} B₂)
    (Z : Representations.{u} Q₁.leviPair) (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (s : ℂ) (hs : ∀ v, Z.action Q₁.gradingInLevi v = s • v)
    (n : ℕ) (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (d : TauCeti.Comodule ℂ B₂ U)
    {ι κ : Type u} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι ℂ (N.relativeCompactTangentQuotient hB₂))
    (w : ι → ℂ) (hw : ∀ i, N.relativeCompactTangentQuotientGrading hB₂ t (b i) = w i • b i)
    (c : Module.Basis κ ℂ U) (z : κ → ℂ) (m : ℝ) (hm : ∀ j, (z j).re ≤ m)
    (hz : letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom d
      ∀ j, RationalComodule.lieAction (B := B₁) U t (c j) = z j • c j)
    (f : letI := d; letI := (Y n Z).coaction; Hom ℂ B₂ U (Y n Z).V)
    (hf : letI := d; letI := (Y n Z).coaction; f ≠ 0) :
    (s + (R).determinant.differential ((R).parabolicPair.inclusion t)).re ≤
      (∑ i, max 0 (w i).re) + m := by
  classical
  have hj : Q₂.l.incl.comp (R).ambientPair.inclusion = Q₁.ambientPair.inclusion :=
    LieHom.ext N.relativeAmbient_inclusion_to_ambient
  have ha := N.relativeAmbient_adjoint_to_ambient
  have hd := GKCoordinates.subpair_adjoint_differential Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    hj ha Q₁.ambient_adjoint_differential
  have hc := GKCoordinates.subpair_inclusion_conjugateTangent Q₂.l.incl Subtype.val_injective hj ha
    (Q₁.ambientPair.inclusion_conjugateTangent Q₁.ambient_preservesBracket
      Q₁.ambient_adjoint_differential (LieAlgebra.center_eq_bot («R» := ℂ) (L := 𝔤)))
  have hEigenLift := Q₂.leviPair.exists_zuckermanDerived_compactEigenvector hB₂
    (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact hB₁ Q₂.levi_preservesBracket
    (R).ambient_bracket (outerLevi_inclusion_injective (Q₂ := Q₂))
    Q₂.levi_adjoint_differential hd hc hred₂ hred₁ ((R).normalizedCoinductionFunctor.obj Z)
    n U d t b w hw c z hz f hf
  obtain ⟨S, j, v, hv, he⟩ := hEigenLift
  rw [N.relativeAmbient_inclusion_grading t ht] at he
  have h := N.relativeNormalizedCoinduction_eigenvalue_re_ge Z t ht s hs _ v hv he
  have hsum : (∑ i ∈ S.val, w i).re ≤ ∑ i, max 0 (w i).re := by
    rw [Complex.re_sum]
    exact (Finset.sum_le_sum fun i _ ↦ le_max_right 0 (w i).re).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S.val)
        fun i _ _ ↦ le_max_left 0 (w i).re)
  exact h.trans (by rw [Complex.add_re]; exact add_le_add hsum (hm j))

/-- Compact semisimplicity lifts each compact type in an outer-Levi
subquotient to a nonzero morphism into the relative induction. -/
theorem exists_relativeRightInduction_compactHom_of_subquotient
    (hred₂ : IsLinearlyReductive.{u} B₂) (Z : Representations.{u} Q₁.leviPair)
    (n : ℕ) (L : Representations.{u} Q₂.leviPair)
    (hL : Representations.IsSubquotient L (Y n Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) :
    letI := σ.action; letI := (Y n Z).coaction
    ∃ f : Hom ℂ B₂ (Fin σ.dim → ℂ) (Y n Z).V, f ≠ 0 := by
  obtain ⟨M, i, q, hi, hq⟩ := hL
  letI := σ.action
  letI := L.coaction
  letI := M.coaction
  letI := (Y n Z).coaction
  obtain ⟨f, hf⟩ := hσ
  have hComoduleLift := postcompose_surjective hred₂ (toComoduleHom (morphism_intertwines q)) hq f
  obtain ⟨g, hg⟩ := hComoduleLift
  let a := (toComoduleHom (morphism_intertwines i)).comp g
  refine ⟨a, fun h ↦ hf ?_⟩
  apply LinearMap.ext
  intro x
  have hi₀ : linearMap i (g x) = 0 := by
    change a x = 0
    rw [h, Hom.zero_apply]
  have hg₀ : g x = 0 := hi (hi₀.trans (map_zero (linearMap i)).symm)
  have he := DFunLike.congr_fun hg x
  change linearMap q (g x) = f x at he
  rw [hg₀, map_zero] at he
  exact he.symm

private theorem nonzero_after_transport {V W : Type u} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B₂ W]
    (σ : LeviCompactType B₂) (e : V ≃ₗ[ℂ] (Fin σ.dim → ℂ)) :
    let _ := σ.action
    let _ := transport σ.action e
    ∀ f : Hom ℂ B₂ (Fin σ.dim → ℂ) W, f ≠ 0 → f.comp (transportHom σ.action e) ≠ 0 := by
  let _ := σ.action
  let _ := transport σ.action e
  refine fun f hf h ↦ hf (Hom.ext fun x ↦ ?_)
  have hx : f (e (e.symm x)) = 0 := DFunLike.congr_fun h (e.symm x)
  rwa [e.apply_symm_apply] at hx

private theorem eigenbasis_after_transport {V κ : Type u} [AddCommGroup V] [Module ℂ V]
    (σ : LeviCompactType B₂) (e : V ≃ₗ[ℂ] (Fin σ.dim → ℂ))
    (φ : B₂ →ₗc[ℂ] B₁) (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (c : Module.Basis κ ℂ (Fin σ.dim → ℂ)) (z : κ → ℂ)
    (hz : let _ := corestrictRationalComodule φ σ.action
      ∀ j, RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) t (c j) = z j • c j) :
    let _ := corestrictRationalComodule φ (transport σ.action e)
    ∀ j, RationalComodule.lieAction (B := B₁) V t ((c.map e.symm) j) =
      z j • (c.map e.symm) j := by
  let _ := σ.action
  let _ := transport σ.action e
  let _ := corestrictRationalComodule φ σ.action
  let _ := corestrictRationalComodule φ (transport σ.action e)
  let k := corestrictHom φ (comoduleInverse e (transportHom σ.action e).map_coact)
  refine fun j ↦ ?_
  exact (RationalComodule.differential_natural t k (c j)).trans
    ((congrArg k (hz j)).trans (map_smul k (z j) (c j)))

set_option maxHeartbeats 1050000 in
/-- The Cartan weights of an occurring compact coefficient satisfy a
simultaneous support constraint. The same exterior indices, compact
coefficient index, and opposite PBW word occur in every direction. -/
theorem relativeSubquotient_compact_jointWeight_support
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (hred₁ : IsLinearlyReductive.{u} B₁) (hred₂ : IsLinearlyReductive.{u} B₂)
    (Z : Representations.{u} Q₁.leviPair) {A : Type*} (t : A → AlgebraicGroupLieAlgebra ℂ B₁)
    (s : A → ℂ) (hs : ∀ a v, Z.action (Q₁.leviPair.inclusion (t a)) v = s a • v)
    (n : ℕ) (L : Representations.{u} Q₂.leviPair) (hL : Representations.IsSubquotient L (Y n Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction)
    {ι κ J : Type u} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι ℂ (N.relativeCompactTangentQuotient hB₂))
    (w : A → ι → ℂ)
    (hw : ∀ a i, N.relativeCompactTangentQuotientGrading hB₂ (t a) (b i) = w a i • b i)
    (c : Module.Basis κ ℂ (Fin σ.dim → ℂ)) (z : A → κ → ℂ)
    (hz : letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
      ∀ a j, RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) (t a) (c j) = z a j • c j)
    (bOpp : Module.Basis J ℂ (Q₁.oppositeRadical.comap Q₂.l.incl).toSubmodule)
    (vOpp : A → J → ℂ)
    (hvOpp : ∀ a j, ⁅(R).ambientPair.inclusion (t a), (bOpp j : Q₂.l)⁆ = vOpp a j • (bOpp j : Q₂.l)) :
    ∃ (S : Set.powersetCard ι n) (j : κ) (word : List J),
      (∀ a, (∑ i ∈ S.val, w a i) + z a j =
        s a + (R).determinant.differential ((R).parabolicPair.inclusion (t a)) - (word.map (vOpp a)).sum) ∧
      (word = [] → N.HasRelativeCompactCoefficient hB₁ hB₂ Z σ (b.exteriorPower n S) (c j)) := by
  have hj : Q₂.l.incl.comp (R).ambientPair.inclusion = Q₁.ambientPair.inclusion :=
    LieHom.ext N.relativeAmbient_inclusion_to_ambient
  have ha := N.relativeAmbient_adjoint_to_ambient
  have hd := GKCoordinates.subpair_adjoint_differential Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    hj ha Q₁.ambient_adjoint_differential
  have hc := N.relativeAmbient_inclusion_conjugateTangent
  have hOccurrenceLift := N.exists_relativeRightInduction_compactHom_of_subquotient hred₂ Z n L hL σ hσ
  obtain ⟨f, hf⟩ := hOccurrenceLift
  let U := ULift.{u} (Fin σ.dim → ℂ)
  let e : U ≃ₗ[ℂ] (Fin σ.dim → ℂ) := ULift.moduleEquiv
  let d := transport σ.action e
  let _ := σ.action
  let _ := d
  let _ := (Y n Z).coaction
  let p := transportHom σ.action e
  let φ := (R).compact.coordinate.toCoalgHom
  have hJointEigenLift := Q₂.leviPair.exists_zuckermanDerived_compactJointEigenvector hB₂
    (outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)) (R).compact hB₁ Q₂.levi_preservesBracket
    (R).ambient_bracket (outerLevi_inclusion_injective (Q₂ := Q₂))
    Q₂.levi_adjoint_differential hd hc hred₂ hred₁ ((R).normalizedCoinductionFunctor.obj Z)
    n U d t b w hw (c.map e.symm) z
    (fun a ↦ eigenbasis_after_transport σ e φ (t a) c (z a) (hz a))
    (f.comp p) (nonzero_after_transport σ e f hf)
  obtain ⟨q₀, S, j, hv₀, he₀⟩ := hJointEigenLift
  let E := ⋀[ℂ]^n (N.relativeCompactTangentQuotient hB₂)
  let _ := N.relativeCompactExteriorCoaction hB₁ hB₂ n
  let _ := corestrictRationalComodule φ σ.action
  let _ := corestrictRationalComodule φ d
  let _ := tensor ℂ B₁ E U
  let _ := tensor ℂ B₁ E (Fin σ.dim → ℂ)
  let _ := ((R).normalizedCoinductionFunctor.obj Z).coaction
  let k := corestrictHom φ (comoduleInverse e p.map_coact)
  let q := q₀.comp (Hom.tensorMap (Hom.id ℂ B₁ E) k)
  let v := q (b.exteriorPower n S ⊗ₜ[ℂ] c j)
  have hv : v ≠ 0 := hv₀
  have he (a : A) : ((R).normalizedCoinductionFunctor.obj Z).action
      ((R).ambientPair.inclusion (t a)) v = ((∑ i ∈ S.val, w a i) + z a j) • v :=
    he₀ a
  let T (a : A) := (R).parabolicPair.inclusion (t a)
  let Zₚ := (R).normalizedInflationFunctor.obj Z
  have hT (a : A) : ((T a : (R).parabolic) : Q₂.l) = (R).ambientPair.inclusion (t a) :=
    DFunLike.congr_fun (R).parabolic_inclusion (t a)
  have hscalar (a : A) (u : Zₚ.V) :
      Zₚ.action (T a) u = (s a + (R).determinant.differential (T a)) • u :=
    N.relativeNormalizedInflation_scalar Z (t a) (s a) (hs a) u
  have hcompl : IsCompl (Q₁.oppositeRadical.comap Q₂.l.incl).toSubmodule (R).parabolic.toSubmodule := by
    rw [N.parabolic_eq]
    exact (nestedRelative_isCompl_parabolic_oppositeRadical N).symm
  have hWordLift := RationalCoinduction.coinduced_jointEigenvalue_eq_word (R).parabolic
    Zₚ (R).ambient_bracket hcompl bOpp T vOpp
    (fun a i ↦ by rw [hT]; exact hvOpp a i)
    (fun a ↦ s a + (R).determinant.differential (T a)) hscalar
    (fun a ↦ (∑ i ∈ S.val, w a i) + z a j) v hv
    (fun a ↦ by rw [hT]; exact he a)
  obtain ⟨word, hdetect, hword⟩ := hWordLift
  refine ⟨S, j, word, hword, fun hnil ↦ ?_⟩
  let _ := Zₚ.coaction
  let ε : Hom ℂ B₁ ((R).normalizedCoinductionFunctor.obj Z).V Zₚ.V :=
    ⟨RationalCoinduction.inducingEvaluation (R).parabolic Zₚ (R).ambient_bracket,
      (RationalCoinduction.inducingEvaluation_intertwines (R).parabolic Zₚ (R).ambient_bracket).2.symm⟩
  refine ⟨ε.comp q, ?_⟩
  change RationalCoinduction.inducingEvaluation (R).parabolic Zₚ (R).ambient_bracket v ≠ 0
  have hev := RationalCoinduction.inducingEvaluation_eq_toEnveloping_one
    (R).parabolic Zₚ (R).ambient_bracket v
  have hunit : envelopingAntipode (1 : UniversalEnvelopingAlgebra ℂ Q₂.l) = 1 := by
    simpa only [map_one] using (envelopingAntipode_algebraMap (g := Q₂.l) 1)
  have harg : envelopingAntipode (pbwMonomial ℂ Q₂.l (fun j ↦ (bOpp j : Q₂.l)) word) = 1 := by
    rw [hnil, pbwMonomial_nil, hunit]
  intro hz
  exact hdetect ((congrArg (fun a ↦ RationalCoinduction.toEnveloping
    (R).parabolic Zₚ (R).ambient_bracket v a) harg).trans (hev.symm.trans hz))

set_option maxHeartbeats 750000 in
/-- For tangent directions in the outer Levi Cartan, the exterior
weights have nonzero fine degree and the opposite weights have
strictly negative fine degree. -/
theorem relativeSubquotient_compact_CartanWeight_support
    (hA : AlgebraicPointsSeparate 𝔸) (hB₁ : AlgebraicPointsSeparate B₁)
    (hB₂ : AlgebraicPointsSeparate B₂)
    (hred₁ : IsLinearlyReductive.{u} B₁) (hred₂ : IsLinearlyReductive.{u} B₂)
    (Z : Representations.{u} Q₁.leviPair) {A A' : Type*} (t : A' → AlgebraicGroupLieAlgebra ℂ B₁)
    (T : A' → Q₂.leviCartan) (hT : ∀ a, (T a : Q₂.l) = (R).ambientPair.inclusion (t a))
    (H : A → A') (a₀ : A) (ht : Q₁.leviPair.inclusion (t (H a₀)) = Q₁.gradingInLevi)
    (s : A → ℂ) (hs : ∀ a v, Z.action (Q₁.leviPair.inclusion (t (H a))) v = s a • v)
    (n : ℕ) (L : Representations.{u} Q₂.leviPair) (hL : Representations.IsSubquotient L (Y n Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction)
    {κ : Type u}
    (c : Module.Basis κ ℂ (Fin σ.dim → ℂ)) (z : A → κ → ℂ)
    (hz : letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
      ∀ a j, RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) (t (H a)) (c j) = z a j • c j) :
    ∃ (ι : Type u) (fι : Fintype ι) (b : Module.Basis ι ℂ (N.relativeCompactTangentQuotient hB₂))
      (w : A' → ι → ℂ) (S : Set.powersetCard ι n) (j : κ)
      (word : List (Module.Dual ℂ Q₂.leviCartan)),
      letI := fι
      letI : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
      (∀ a i, N.relativeCompactTangentQuotientGrading hB₂ (t a) (b i) = w a i • b i) ∧
        (∀ i, (w (H a₀) i).re ≠ 0) ∧
        (∀ a, N.PreservesRelativeGradingSigns (T a : Q₂.l) → ∀ i,
          (0 < (w (H a₀) i).re → 0 ≤ (w a i).re) ∧ ((w (H a₀) i).re < 0 → (w a i).re ≤ 0)) ∧
        (∀ a, (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < (w (H a₀) i).re), w a i) =
          LinearMap.trace ℂ _ (N.relativeCompactRadicalAction hB₂ (t a))) ∧
        (∀ α ∈ word, (α (T (H a₀))).re < 0) ∧
        (∀ a, N.PreservesRelativeGradingSigns (T a : Q₂.l) → ∀ α ∈ word, (α (T a)).re ≤ 0) ∧
        (∀ a,
          (∑ i ∈ S.val, w (H a) i) + z a j = s a +
            (R).determinant.differential ((R).parabolicPair.inclusion (t (H a))) -
            (word.map fun α ↦ α (T (H a))).sum) ∧
        (word = [] → N.HasRelativeCompactCoefficient hB₁ hB₂ Z σ (b.exteriorPower n S) (c j)) ∧
        ∀ ε, 0 ≤ ε → N.HasRelativeGradingGap ε →
          (∀ i, ε ≤ (w (H a₀) i).re ∨ (w (H a₀) i).re ≤ -ε) ∧
          (∀ α ∈ word, (α (T (H a₀))).re ≤ -ε) := by
  classical
  have hJointBasis := N.exists_relativeCompactTangentQuotient_jointEigenbasis
    hA hB₂ t T hT (H a₀) ht
  obtain ⟨ι, fι, b, w, hw, hzero, hsign, htrace, hgap⟩ := hJointBasis
  letI := fι
  letI : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hgrade : T (H a₀) = nestedRelativeGrading N :=
    Subtype.ext ((hT (H a₀)).trans (N.relativeAmbient_inclusion_grading (t (H a₀)) ht))
  obtain ⟨J, bOpp, α, hneg, hroot⟩ := N.exists_relativeOppositeCartanWeightBasis
  have hWeightSupport := N.relativeSubquotient_compact_jointWeight_support
    hB₁ hB₂ hred₁ hred₂ Z (t ∘ H) s hs n L hL σ hσ b (w ∘ H) (fun a ↦ hw (H a)) c z hz bOpp
    (fun a k ↦ α k (T (H a))) (fun a k ↦
      by rw [Function.comp_apply, ← hT (H a)]; exact hroot k (T (H a)))
  obtain ⟨S, j, word, hword, hcoef⟩ := hWeightSupport
  refine ⟨ι, fι, b, w, S, j, word.map α, hw, hzero, hsign, htrace, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hβ
    simpa only [hgrade] using hneg k
  · intro a ha β hβ
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hβ
    have hk : (bOpp k : Q₂.l) ≠ 0 := fun h ↦ (bOpp.ne_zero k) (Subtype.ext h)
    exact (ha (bOpp k : Q₂.l) hk _ _ (hroot k (nestedRelativeGrading N)) (hroot k (T a))).2 (hneg k)
  · intro a
    simpa only [List.map_map, Function.comp_def] using hword a
  · intro hnil
    apply hcoef
    cases word with
    | nil => rfl
    | cons a l => simp at hnil
  · intro ε hε hG
    refine ⟨hgap ε hG, ?_⟩
    intro β hβ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hβ
    rw [hgrade]
    have hj : (bOpp j : Q₂.l) ≠ 0 := fun h ↦ bOpp.ne_zero j (Subtype.ext h)
    rcases hG (bOpp j : Q₂.l) hj _ (hroot j (nestedRelativeGrading N)) with he | he | he
    · linarith [hneg j]
    · linarith [hneg j]
    · exact he

/-- Equality in one grading direction determines the exterior subset and
eliminates the opposite word from the simultaneous support equation. -/
theorem relativeJointWeight_support_at_gradingEquality
    {A ι κ J : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (a₀ : A) (w : A → ι → ℂ) (z : A → κ → ℂ) (vOpp : A → J → ℂ)
    (s : A → ℂ) (m : ℝ)
    (hw : ∀ i, (w a₀ i).re ≠ 0) (hz : ∀ j, (z a₀ j).re ≤ m)
    (he : (s a₀).re = (∑ i, max 0 (w a₀ i).re) + m)
    (S : Set.powersetCard ι n) (j : κ) (word : List J)
    (hvOpp : ∀ k ∈ word, (vOpp a₀ k).re < 0)
    (hs : ∀ a, (∑ i ∈ S.val, w a i) + z a j = s a - (word.map (vOpp a)).sum) :
      S.val = Finset.univ.filter (fun i ↦ 0 < (w a₀ i).re) ∧ (z a₀ j).re = m ∧ word = [] ∧
      ∀ a, (∑ i ∈ S.val, w a i) + z a j = s a := by
  classical
  let d (i : ι) : ℝ := max 0 (w a₀ i).re - if i ∈ S.val then (w a₀ i).re else 0
  have hd (i : ι) : 0 ≤ d i := by
    unfold d
    split_ifs
    · exact sub_nonneg.mpr (le_max_right _ _)
    · exact sub_nonneg.mpr (le_max_left _ _)
  have hsum : (∑ i, d i) = (∑ i, max 0 (w a₀ i).re) - ∑ i ∈ S.val, (w a₀ i).re := by
    unfold d
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp
  have hword (l : List J) : (∀ k ∈ l, (vOpp a₀ k).re < 0) → ((l.map (vOpp a₀)).sum).re ≤ 0 := by
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      exact add_nonpos (hl a (by simp)).le (ih fun k hk ↦ hl k (List.mem_cons_of_mem _ hk))
  have hw₀ := hword word hvOpp
  have ha := congrArg Complex.re (hs a₀)
  rw [Complex.add_re, Complex.re_sum, Complex.sub_re, he] at ha
  have hnonneg : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ ↦ hd i)
  rw [hsum] at hnonneg
  have hmatch : (z a₀ j).re = m := by linarith [hz j]
  have hzero : (∑ i, d i) = 0 := by rw [hsum]; linarith [hz j]
  have hempty : word = [] := by
    have hz' : ((word.map (vOpp a₀)).sum).re = 0 := by linarith [hz j]
    cases word with
    | nil => rfl
    | cons a l =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re] at hz'
      linarith [hvOpp a (by simp), hword l (fun k hk ↦ hvOpp k (List.mem_cons_of_mem _ hk))]
  have hmem : S.val = Finset.univ.filter (fun i ↦ 0 < (w a₀ i).re) := by
    ext i
    have hle : d i ≤ ∑ k, d k := Finset.single_le_sum (fun k _ ↦ hd k) (Finset.mem_univ i)
    rw [hzero] at hle
    have hdi := le_antisymm hle (hd i)
    change max 0 (w a₀ i).re - (if i ∈ S.val then (w a₀ i).re else 0) = 0 at hdi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S.val
    · rw [if_pos hi] at hdi
      exact iff_of_true hi (lt_of_le_of_ne (by linarith [le_max_left 0 (w a₀ i).re]) (hw i).symm)
    · rw [if_neg hi, sub_zero] at hdi
      exact iff_of_false hi (not_lt_of_ge (hdi ▸ le_max_right 0 (w a₀ i).re))
  refine ⟨hmem, hmatch, hempty, fun a ↦ ?_⟩
  simpa only [hempty, List.map_nil, List.sum_nil, sub_zero] using hs a

/-- The grading defect is a sum of three nonnegative terms, each zero
or at least the common lower bound. -/
theorem relativeWeight_support_grading_gap
    {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (hε : 0 < ε) (w : ι → ℂ)
    (hw : ∀ i, ε ≤ (w i).re ∨ (w i).re ≤ -ε)
    (S : Finset ι) (z p : ℂ) (m : ℝ)
    (hz : z.re = m ∨ z.re ≤ m - ε) (word : List J) (β : J → ℂ)
    (hβ : ∀ j ∈ word, (β j).re ≤ -ε)
    (he : (∑ i ∈ S, w i) + z = p - (word.map β).sum) :
    m + (∑ i, max 0 (w i).re) - p.re = 0 ∨
      ε ≤ m + (∑ i, max 0 (w i).re) - p.re := by
  let d (i : ι) : ℝ := max 0 (w i).re - if i ∈ S then (w i).re else 0
  have hdi (i : ι) : d i = 0 ∨ ε ≤ d i := by
    rcases hw i with hp | hn
    · by_cases hi : i ∈ S
      · exact Or.inl (by simp [d, max_eq_right (hε.le.trans hp), hi])
      · exact Or.inr (by simpa [d, max_eq_right (hε.le.trans hp), hi] using hp)
    · have hi₀ : (w i).re ≤ 0 := by linarith
      by_cases hi : i ∈ S
      · exact Or.inr (by simp only [d, max_eq_left hi₀, if_pos hi, zero_sub]; linarith)
      · exact Or.inl (by simp [d, max_eq_left hi₀, hi])
  have hdp (i : ι) : 0 ≤ d i := (hdi i).elim
    (fun h ↦ h.symm ▸ le_rfl) (hε.le.trans ·)
  have hd : (∑ i, d i) = 0 ∨ ε ≤ ∑ i, d i := by
    by_cases h : ∀ i, d i = 0
    · exact Or.inl (by simp [h])
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr (((hdi i).resolve_left hi).trans
        (Finset.single_le_sum (fun j _ ↦ hdp j) (Finset.mem_univ i)))
  have hsum : (∑ i, d i) = (∑ i, max 0 (w i).re) - ∑ i ∈ S, (w i).re := by
    unfold d
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp
  have hword (l : List J) (hl : ∀ j ∈ l, (β j).re ≤ -ε) :
      ((l.map β).sum).re = 0 ∨ ((l.map β).sum).re ≤ -ε := by
    induction l with
    | nil => exact Or.inl (by simp)
    | cons j l ih =>
      have hj := hl j (by simp)
      have htail := ih (fun k hk ↦ hl k (List.mem_cons_of_mem _ hk))
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      exact Or.inr (by rcases htail with h | h <;> linarith)
  have hp := congrArg Complex.re he
  rw [Complex.add_re, Complex.re_sum, Complex.sub_re] at hp
  have hb := hword word hβ
  rcases hd with hd | hd <;> rcases hz with hz | hz <;> rcases hb with hb | hb
  all_goals first | (left; linarith) | (right; linarith)

set_option maxHeartbeats 550000 in
/-- Every compact type occurring in an outer-Levi subquotient satisfies
the same relative grading bound. -/
theorem relativeSubquotient_compact_grading_bound
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (hred₁ : IsLinearlyReductive.{u} B₁) (hred₂ : IsLinearlyReductive.{u} B₂)
    (Z : Representations.{u} Q₁.leviPair) (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (s : ℂ) (hs : ∀ v, Z.action Q₁.gradingInLevi v = s • v)
    (n : ℕ) (L : Representations.{u} Q₂.leviPair)
    (hL : Representations.IsSubquotient L (Y n Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction)
    {ι κ : Type u} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι ℂ (N.relativeCompactTangentQuotient hB₂))
    (w : ι → ℂ) (hw : ∀ i, N.relativeCompactTangentQuotientGrading hB₂ t (b i) = w i • b i)
    (c : Module.Basis κ ℂ (Fin σ.dim → ℂ)) (z : κ → ℂ) (m : ℝ) (hm : ∀ j, (z j).re ≤ m)
    (hz : letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
      ∀ j, RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) t (c j) = z j • c j) :
    (s + (R).determinant.differential ((R).parabolicPair.inclusion t)).re ≤
      (∑ i, max 0 (w i).re) + m := by
  have hSubquotientLift := N.exists_relativeRightInduction_compactHom_of_subquotient hred₂ Z n L hL σ hσ
  obtain ⟨a, ha⟩ := hSubquotientLift
  let U := ULift.{u} (Fin σ.dim → ℂ)
  let e : U ≃ₗ[ℂ] (Fin σ.dim → ℂ) := ULift.moduleEquiv
  let _ := σ.action
  let _ := transport σ.action e
  let _ := (Y n Z).coaction
  exact N.relativeRightInduction_compact_grading_bound hB₁ hB₂ hred₁ hred₂ Z t ht s hs
    n U (transport σ.action e) b w hw (c.map e.symm) z m hm
    (eigenbasis_after_transport σ e (R).compact.coordinate.toCoalgHom t c z hz)
    (a.comp (transportHom σ.action e)) (nonzero_after_transport σ e a ha)

set_option maxHeartbeats 650000 in
/-- The same estimate expressed using the trace on the positive relative
compact tangent and an upper bound for the weights of the compact type. -/
theorem relativeSubquotient_compact_grading_trace_bound
    (hA : AlgebraicPointsSeparate 𝔸)
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (hred₁ : IsLinearlyReductive.{u} B₁) (hred₂ : IsLinearlyReductive.{u} B₂)
    (Z : Representations.{u} Q₁.leviPair) (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (s : ℂ) (hs : ∀ v, Z.action Q₁.gradingInLevi v = s • v)
    (n : ℕ) (L : Representations.{u} Q₂.leviPair)
    (hL : Representations.IsSubquotient L (Y n Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (m : ℝ)
    (hσw : letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
      let A := RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) t
      (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧ ∀ z : ℂ, m < z.re → A.eigenspace z = ⊥) :
    (s + (R).determinant.differential ((R).parabolicPair.inclusion t)).re ≤
      (LinearMap.trace ℂ _
        (LieCochain.spectralPartAction (N.relativeCompactTangentGrading hB₂ t)
          {z : ℂ | 0 < z.re})).re + m := by
  classical
  letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
  let A := RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) t
  have hTraceBasis := N.relativeCompactTangentQuotient_eigenbasis_trace hA hB₂ t ht
  obtain ⟨I, fI, b, w, hw, htrace⟩ := hTraceBasis
  letI : Fintype I := fI
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  obtain ⟨J, c, z, hz⟩ := LieCochain.exists_eigenbasis_of_iSup_eq_top A hσw.1
  have hm (j : J) : (z j).re ≤ m := by
    apply le_of_not_gt
    intro h
    have he := Module.End.mem_eigenspace_iff.mpr (hz j)
    exact c.ne_zero j ((Submodule.mem_bot ℂ).mp (hσw.2 (z j) h ▸ he))
  let r : J ≃ ULift.{u} J := Equiv.ulift.symm
  have hz' (j : ULift.{u} J) : A ((c.reindex r) j) =
      z (r.symm j) • (c.reindex r) j := by
    rw [Module.Basis.reindex_apply]
    exact hz (r.symm j)
  have hb := N.relativeSubquotient_compact_grading_bound hB₁ hB₂ hred₁ hred₂ Z t ht s hs
    n L hL σ hσ b w hw (c.reindex r) (fun j ↦ z (r.symm j)) m
      (fun j ↦ hm (r.symm j)) hz'
  rwa [htrace] at hb

/-- After cancellation of the compact radical trace, the normalized fine
scalar and the noncompact relative trace bound the compact type from below. -/
theorem relativeSubquotient_noncompact_grading_bound
    (hA : AlgebraicPointsSeparate 𝔸)
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (hred₁ : IsLinearlyReductive.{u} B₁) (hred₂ : IsLinearlyReductive.{u} B₂)
    (Z : Representations.{u} Q₁.leviPair) (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (s : ℂ) (hs : ∀ v, Z.action Q₁.gradingInLevi v = s • v)
    (n : ℕ) (L : Representations.{u} Q₂.leviPair)
    (hL : Representations.IsSubquotient L (Y n Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (m : ℝ)
    (hσw : letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
      let A := RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) t
      (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧ ∀ z : ℂ, m < z.re → A.eigenspace z = ⊥) :
    (s + LinearMap.trace ℂ _ (N.relativeNoncompactRadicalAction hA hB₂ t)).re ≤ m := by
  have h := N.relativeSubquotient_compact_grading_trace_bound hA hB₁ hB₂ hred₁ hred₂
    Z t ht s hs n L hL σ hσ m hσw
  rw [N.relativeCompactTangentGrading_trace_eq_radicalTrace hB₂ t ht,
    N.relativeDeterminant_differential_eq_compact_add_noncompact hA hB₂ t] at h
  simp only [Complex.add_re] at h ⊢
  linarith

/-- The actual relative right cohomology modules have finite outer compact
multiplicities. The fine inducing coefficient is admissible, and its
grading is realized by a compact tangent vector. -/
theorem finite_relativeRightInduction_compactHom
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (hred₁ : IsLinearlyReductive.{u} B₁) (hred₂ : IsLinearlyReductive.{u} B₂)
    (Z : Representations.{u} Q₁.leviPair) (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (s : ℂ) (hs : ∀ v, Z.action Q₁.gradingInLevi v = s • v)
    (hZ : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B₁ U), letI := c; letI := Z.coaction
        Module.Finite ℂ (Hom ℂ B₁ U Z.V))
    (n : ℕ) (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (c : TauCeti.Comodule ℂ B₂ U) :
    letI := c; letI := (Y n Z).coaction; Module.Finite ℂ (Hom ℂ B₂ U (Y n Z).V) := by
  have hj : Q₂.l.incl.comp (R).ambientPair.inclusion = Q₁.ambientPair.inclusion :=
    LieHom.ext N.relativeAmbient_inclusion_to_ambient
  have ha := N.relativeAmbient_adjoint_to_ambient
  have hd := GKCoordinates.subpair_adjoint_differential Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    hj ha Q₁.ambient_adjoint_differential
  have hc := GKCoordinates.subpair_inclusion_conjugateTangent Q₂.l.incl Subtype.val_injective hj ha
    (Q₁.ambientPair.inclusion_conjugateTangent Q₁.ambient_preservesBracket
      Q₁.ambient_adjoint_differential (LieAlgebra.center_eq_bot («R» := ℂ) (L := 𝔤)))
  have hk := outerLevi_inclusion_conjugateTangent (Q₂ := Q₂)
  exact Q₂.leviPair.finite_zuckermanDerived_compactHom hB₂ hk (R).compact hB₁
    Q₂.levi_preservesBracket (R).ambient_bracket (outerLevi_inclusion_injective (Q₂ := Q₂))
    Q₂.levi_adjoint_differential hd hc hred₂ hred₁
    ((R).normalizedCoinductionFunctor.obj Z)
    (N.finite_relativeNormalizedCoinduction_compactHom hB₁ Z t ht s hs hZ) n U c

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]

/-- The upper bound for outer right induction applies to the actual
intermediate relative cohomology in every degree. -/
theorem outerRightInduction_relative_isZero_above_degree
    (hreal : P.AdjointDefinedOverReal)
    (hA : AlgebraicPointsSeparate 𝔸)
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (hred₁ : IsLinearlyReductive.{u} B₁) (hred₂ : IsLinearlyReductive.{u} B₂)
    (D : ι → TauCeti.Subcoalgebra ℂ 𝔸)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B₂)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : 𝔸))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B₂))
    (Z : Representations.{u} Q₁.leviPair) (t : AlgebraicGroupLieAlgebra ℂ B₁)
    (ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi)
    (s : ℂ) (hs : ∀ v, Z.action Q₁.gradingInLevi v = s • v)
    (hZ : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B₁ U), letI := c; letI := Z.coaction
        Module.Finite ℂ (Hom ℂ B₁ U Z.V))
    (a n : ℕ) (hn : Q₂.degree < n) :
    IsZero (Q₂.rightCohomologicalInduction n (Y a Z)) :=
  Q₂.rightCohomologicalInduction_isZero_above_degree_of_finiteMultiplicity hreal hA hB₂
    D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ (Y a Z)
    (N.finite_relativeRightInduction_compactHom hB₁ hB₂ hred₁ hred₂ Z t ht s hs hZ a) n hn

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData

namespace ClassicalFPP.BottomLayerCartan

open SectionFour

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (h : C.ContainsLambdaAParabolic a)

local notation "𝔸" => ℂ ⊗[ℝ] A₀
local notation "C₁" => C.projectedParameterCompactStabilizer a
local notation "hne" => C.ne_zero_of_containsLambdaAParabolic a h
local notation "hc" => C.projectedParameterCompactStabilizer_connected a
local notation "hp" => C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc
local notation "Q₁" => C.projectedParameterParabolic a ha hne
local notation "N" => C.projectedNestedParabolic a ha hne h hp hc
local notation "R" => (N).relative
local notation:max "L" n:arg Z:arg => ((R).rightInductionFunctor Q.levi_preservesBracket n).obj Z

/-- For the projected parabolic, the upper-degree condition on outer
induction follows from admissibility and the infinitesimal character of
the original inducing coefficient. -/
def projectedRightInductionStagesIsoObj_of_relativeVanishing
    (l₁ : WithConv (C₁ →ₗ[ℂ] ℂ)) (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ 1 = 1)
    (l₂ : WithConv (B →ₗ[ℂ] ℂ)) (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ 1 = 1)
    (E : ι → TauCeti.Subcoalgebra ℂ 𝔸)
    (hE : DirectSum.IsInternal (fun i ↦ (E i).toSubmodule))
    (hEfin : ∀ i, FiniteDimensional ℂ (E i).toSubmodule)
    (F : κ → TauCeti.Subcoalgebra ℂ B)
    (hF : DirectSum.IsInternal (fun i ↦ (F i).toSubmodule))
    (hFfin : ∀ i, FiniteDimensional ℂ (F i).toSubmodule)
    (i₀ : ι) (hi₀ : (E i₀).toSubmodule = ℂ ∙ (1 : 𝔸))
    (j₀ : κ) (hj₀ : (F j₀).toSubmodule = ℂ ∙ (1 : B))
    (Z : Representations.{u} (Q₁).leviPair) (hZ : Z.IsHarishChandra)
    (lam : Module.Dual ℂ (Q₁).C.h) (hχ : (Q₁).HasLeviInfinitesimalCharacter Z lam)
    (hrel : ∀ n : ℕ, (R).degree < n → IsZero (L n Z)) :
    (Q₁).rightCohomologicalInduction (Q₁).degree Z ≅
      Q.rightCohomologicalInduction Q.degree (L (R).degree Z) := by
  refine C.projectedRightInductionStagesIsoObj_of_vanishing a ha h l₁ hl₁ h₁ l₂ hl₂ h₂ Z hrel ?_
  let C₀ := C.projectedParameterBottomLayerCartan a ha hne hp hc
  let t := C₀.tangent C₀.compactGrading
  obtain ⟨p, _, hscalar⟩ := hχ
  obtain ⟨s, hs⟩ := (Q₁).exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hscalar
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ C₁ U) :
      letI := c; letI := Z.coaction; Module.Finite ℂ (Hom ℂ C₁ U Z.V) :=
    Z.finite_compactHom hZ U c
  let hred₁ := CompactHecke.isLinearlyReductive_of_normalizedIntegral hp l₁ hl₁ h₁
  let hred₂ := CompactHecke.isLinearlyReductive_of_normalizedIntegral C.leviPoints l₂ hl₂ h₂
  exact fun b n _ hn ↦ (N).outerRightInduction_relative_isZero_above_degree C.realAdjoint C.ambientPoints
      hp C.leviPoints hred₁ hred₂ E hE hEfin F hF hFfin i₀ hi₀ j₀ hj₀ Z t
      C₀.levi_inclusion_tangent_compactGrading s hs hfin b n hn

end ClassicalFPP.BottomLayerCartan
