import ClassicalFPP.SectionFourTrivialFramedWallInjectivity
import ClassicalFPP.SectionFourTrivialCompactBlockSemisimple
import ClassicalFPP.SectionFourLemma47ParameterEvaluation
import ClassicalFPP.SectionFourTrivialFixedFibreWallEvaluation

noncomputable section

set_option quotPrecheck false

open LieAlgebra Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private abbrev FramedWallFactorInjectivity
    {GWall GNative GBlock F S E : Type} [Monoid GWall] [Monoid GNative] [Monoid GBlock]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup E] [Module ℂ E]
    (i : GWall →* GNative) (j : GWall →* GBlock)
    (π : Representation ℂ GNative S) (μ : Representation ℂ GNative F)
    (θ : Representation ℂ GBlock F) (ev : S →ₗ[ℂ] E)
    (Equivariant : (F →ₗ[ℂ] E) → Prop) (frame : F →ₗ[ℂ] F) : Prop :=
  ∀ {T U V : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    (π' : Representation ℂ GNative T) (ρ : Representation ℂ GWall U) (ρ' : Representation ℂ GWall V)
    (R : Representation.IntertwiningMap (π.comp i) ρ)
    (R' : Representation.IntertwiningMap (π'.comp i) ρ')
    (B : ρ.IntertwiningMap ρ') (A₁ : π.IntertwiningMap π')
    (ε₀ : U →ₗ[ℂ] E), ε₀.comp R.toLinearMap = ev →
    (∀ v, R' (A₁ v) = B (R v)) →
    (∀ (b : Representation.IntertwiningMap (θ.comp j) ρ) (D : Subrepresentation θ), IsAtom D →
      ∀ F₀ : F →ₗ[ℂ] E, Equivariant F₀ →
        (∀ v, ε₀ (b v) = F₀ (frame v)) →
        (∃ v ∈ D.toSubmodule, ε₀ (b v) ≠ 0) →
        ∃ v ∈ D.toSubmodule, B (b v) ≠ 0) →
    Function.Injective (IntertwiningMap.llcomp μ π π' A₁)

variable {r m R j b : ℕ}

local notation "n" => r + 1
local notation "J₀" => Lemma47SplitBlock R j b
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] C
local notation "P" => originalSymplecticCartanPair n
local notation "K" => WithConv (A →ₐ[ℂ] ℂ)
local notation:max "Coord" w:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w)
local notation:max "Pts" w:arg => WithConv ((Coord w) →ₐ[ℂ] ℂ)

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
    (x : Fin (r + 1) → ℝ) (d : Lemma47SplitBlock R j b → ℝ)

local notation "fine" => lemma47ProductBlockLabel («n» := r) e
local notation "a₀" => lemma47NativePointOfMatrix n (lemma47CompactIsotropicFrame e)
local notation "N" => lemma47SplitNormalizedData («n» := n) x
local notation "χ" t => lemma47SplitDeterminantParameters («n» := n) x d t
local notation "Std" t => (N).parameterFunctor (χ t) (P).preservesBracket
local notation "Ev" t => (N).parameterEvaluation (P).preservesBracket (χ t)

/-- Injectivity on a compact multiplicity for an equivalent tensor
realization detects every vector contributing to the inducing
evaluation on the given constituent. -/
theorem wallAtom_nonzero_of_compactMultiplicity
    {G H U V W L : Type*} [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup L] [Module ℂ L]
    (j : H →* G) (θ : Representation ℂ G U) (D : Subrepresentation θ)
    (σ : Representation ℂ H W) (ρ : Representation ℂ H V) (ρ' : Representation ℂ H L)
    (E : σ.Equiv (D.toRepresentation.comp j))
    (f : Representation.IntertwiningMap (θ.comp j) ρ) (T : ρ.IntertwiningMap ρ')
    (hT : Function.Injective (IntertwiningMap.llcomp σ ρ ρ' T))
    (u : U) (hu : u ∈ D.toSubmodule) (hf : f u ≠ 0) :
    ∃ z ∈ D.toSubmodule, T (f z) ≠ 0 := by
  let i : Representation.IntertwiningMap (D.toRepresentation.comp j) (θ.comp j) :=
    ⟨D.toSubmodule.subtype,fun _ ↦ rfl⟩
  let L := f.comp (i.comp E.toIntertwiningMap)
  by_contra h
  have hz : IntertwiningMap.llcomp σ ρ ρ' T L = 0 := by
    ext z
    exact not_not.mp (fun hn ↦ h ⟨(E z).val,(E z).property,hn⟩)
  have hL : L = 0 := (injective_iff_map_eq_zero _).mp hT L hz
  obtain ⟨z,hz⟩ := E.toLinearEquiv.surjective ⟨u,hu⟩
  apply hf
  have he : (E z).val = u := congrArg Subtype.val hz
  have hzero := DFunLike.congr_fun hL z
  change f (E z).val = 0 at hzero
  exact (congrArg (fun v ↦ f v) he).symm.trans hzero


set_option maxHeartbeats 1250000 in
set_option maxRecDepth 2500 in
/-- On the actual standard module of a fine parabolic, nonzero maps in the
kernel of a wall operator would give a contributing atom of the
coarsened compact block group. The evaluation entering the atom test
is equivariant under the actual fine compact stabilizer, and the
change of frame is the one in Lemma 4.7. -/
theorem lemma47_framed_wall_factor_injective
    {G : Type} [Fintype G] [DecidableEq G]
    (label : Option J₀ → G) (w : Fin n → ℝ)
    (hlabel : ∀ i j, |w i| = |w j| → (label ∘ fine) i = (label ∘ fine) j)
    (τ : CompactType C) (t : J₀ → ℂ) (Z : PairModule (lemma47SplitLeviPair («n» := n) x)) :
    let S := ((Std t).obj Z)
    let π := pointRepresentation S.coaction
    let μ := pointRepresentation τ.action
    let θ := matrixBlockPointRepresentation (label ∘ fine) τ.action
    let i := BialgHom.mapDomain (lemma47SplitCompactComplexRestriction w)
    ∃ (j : Pts w →* matrixBlockPoints (label ∘ fine)) (a : Representation.Equiv (θ.comp j) (μ.comp i)),
      (∀ k, matrixBlockPointsEmbedding (label ∘ fine) (j k) =
        (lemma47CompactIsotropicFrame e)⁻¹ * lemma47SignedWallNativePoint w k *
          lemma47CompactIsotropicFrame e) ∧
      (∀ v, a v = μ a₀ v) ∧
      FramedWallFactorInjectivity (GWall := Pts w) (GNative := K)
        (GBlock := matrixBlockPoints (label ∘ fine)) i j π μ θ ((Ev t) Z)
        (fun F₀ ↦ ∀ p : Coord x →ₐ[ℂ] ℂ, ∀ v,
          F₀ (atPoint (p.comp (lemma47SplitCompactComplexRestriction x).toAlgHom) τ.action v) =
            atPoint p Z.coaction (F₀ v))
        (μ a₀) := by
  intro S π μ θ i
  obtain ⟨j, a, hj, ha⟩ := exists_lemma47_wall_frame_equiv e label w hlabel τ
  refine ⟨j, a, hj, ha, ?_⟩
  intro T U V _ _ _ _ _ _ π' ρ ρ' R R' B A₁ ε₀ heval hKS hLocal
  let _ : IsSemisimpleRepresentation θ := matrixBlockPointRepresentation_semisimple (label ∘ fine) τ.action
  have hA := compactCoordinateAlgebraicPointsSeparate n
  have hspan := lemma47_original_parabolic_compact_tangent_span n x
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hne
  let fL : Representation.IntertwiningMap (μ.comp i) (π.comp i) :=
    ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (i k)⟩
  let b₀ := R.comp (fL.comp a.toIntertwiningMap)
  let F := ((Ev t) Z).comp f.toLinearMap
  have hF (v : Fin τ.dim → ℂ) : ε₀ (b₀ v) = F (μ a₀ v) := by
    change ε₀ (R (f (a v))) = (Ev t) Z (f (μ a₀ v))
    have hv := LinearMap.congr_fun heval (f (a v))
    change ε₀ (R (f (a v))) = (Ev t) Z (f (a v)) at hv
    exact hv.trans (congrArg (fun u ↦ (Ev t) Z (f u)) (ha v))
  have hnonzero : ε₀.comp b₀.toLinearMap ≠ 0 := by
    intro hz
    apply hne
    apply (N).parameterEvaluation_pointMap_eq_zero (P).preservesBracket (χ t) Z hA hspan τ.action f
    intro v
    obtain ⟨z, rfl⟩ := a.toLinearEquiv.surjective v
    have hz' := LinearMap.congr_fun hz z
    change ε₀ (R (f (a z))) = 0 at hz'
    exact (LinearMap.congr_fun heval (f (a z))).symm.trans hz'
  have hχ : ((χ t).value : Coord x) = 1 := rfl
  have hcov (p : Coord x →ₐ[ℂ] ℂ) (v : Fin τ.dim → ℂ) :
      F (atPoint (p.comp (lemma47SplitCompactComplexRestriction x).toAlgHom) τ.action v) =
        atPoint p Z.coaction (F v) := by
    let q := p.comp (lemma47SplitCompactComplexRestriction x).toAlgHom
    have hf := LinearMap.congr_fun (f.isIntertwining' (toConv q)) v
    change f (atPoint q τ.action v) = atPoint q S.coaction (f v) at hf
    exact (congrArg ((Ev t) Z) hf).trans
      (normalizedEvaluation_atPoint_fixedFibre (N) (P).preservesBracket (χ t) Z hχ p (f v))
  obtain ⟨D, hD, hv⟩ := exists_detected_atom_of_semisimple θ _ hnonzero
  obtain ⟨v, _, hb⟩ := hLocal b₀ D hD F hcov hF hv
  apply hb
  change B (R (f (a v))) = 0
  have hzero := DFunLike.congr_fun hf (a v)
  change A₁ (f (a v)) = 0 at hzero
  rw [← hKS, hzero, map_zero]

end ClassicalFPP.SectionFour
