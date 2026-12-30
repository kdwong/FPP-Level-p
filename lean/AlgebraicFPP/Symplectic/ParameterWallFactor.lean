import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialFramedWallInjectivity
import ClassicalFPP.SectionFourTrivialCompactBlockSemisimple
import ClassicalFPP.SectionFourLemma47ParameterEvaluation
import ClassicalFPP.SectionFourTrivialFixedFibreWallEvaluation
import ClassicalFPP.OrdinaryCompactLeviRestriction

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

def FramedWallFactorInjectivity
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

private theorem framedWallFactor_of_evaluation
    {GWall GNative GBlock F S E : Type} [Monoid GWall] [Monoid GNative] [Group GBlock]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup E] [Module ℂ E]
    (i : GWall →* GNative) (j : GWall →* GBlock)
    (π : Representation ℂ GNative S) (μ : Representation ℂ GNative F)
    (θ : Representation ℂ GBlock F) (ev : S →ₗ[ℂ] E)
    (Equivariant : (F →ₗ[ℂ] E) → Prop) (frame : F →ₗ[ℂ] F)
    [IsSemisimpleRepresentation θ] (a : Representation.Equiv (θ.comp j) (μ.comp i))
    (ha : ∀ v, a v = frame v)
    (hdet : ∀ f : μ.IntertwiningMap π, (∀ v, ev (f v) = 0) → f = 0)
    (hcov : ∀ f : μ.IntertwiningMap π, Equivariant (ev.comp f.toLinearMap)) :
    FramedWallFactorInjectivity i j π μ θ ev Equivariant frame := by
  intro T U V _ _ _ _ _ _ π' ρ ρ' R R' B A₁ ε₀ heval hKS hLocal
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hne
  let fL : Representation.IntertwiningMap (μ.comp i) (π.comp i) :=
    ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (i k)⟩
  let b₀ := R.comp (fL.comp a.toIntertwiningMap)
  let F₀ := (ev).comp f.toLinearMap
  have hF (v : F) : ε₀ (b₀ v) = F₀ (frame v) := by
    change ε₀ (R (f (a v))) = ev (f (frame v))
    have hv := LinearMap.congr_fun heval (f (a v))
    change ε₀ (R (f (a v))) = ev (f (a v)) at hv
    exact hv.trans (congrArg (fun u ↦ ev (f u)) (ha v))
  have hnonzero : ε₀.comp b₀.toLinearMap ≠ 0 := by
    intro hz
    apply hne
    apply hdet f
    intro v
    obtain ⟨z, rfl⟩ := a.toLinearEquiv.surjective v
    have hz' := LinearMap.congr_fun hz z
    change ε₀ (R (f (a z))) = 0 at hz'
    exact (LinearMap.congr_fun heval (f (a z))).symm.trans hz'
  obtain ⟨D, hD, hv⟩ := exists_detected_atom_of_semisimple θ _ hnonzero
  obtain ⟨v, _, hb⟩ := hLocal b₀ D hD F₀ (hcov f) hF hv
  apply hb
  change B (R (f (a v))) = 0
  have hzero := DFunLike.congr_fun hf (a v)
  change A₁ (f (a v)) = 0 at hzero
  rw [← hKS, hzero, map_zero]


/-- On a normalized induction with trivial compact twist the wall
test is reduced to evaluation on the untwisted inducing fibre. -/
theorem normalizedWallFactor
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (hA : AlgebraicPointsSeparate A)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hχ : (χ.value : B) = 1)
    {GWall GBlock F : Type} [Monoid GWall] [Group GBlock] [AddCommGroup F] [Module ℂ F]
    (c : TauCeti.Comodule ℂ A F)
    (i : GWall →* WithConv (A →ₐ[ℂ] ℂ)) (j : GWall →* GBlock)
    (θ : Representation ℂ GBlock F) [IsSemisimpleRepresentation θ]
    (a : Representation.Equiv (θ.comp j) ((pointRepresentation c).comp i)) (frame : F →ₗ[ℂ] F)
    (ha : ∀ v, a v = frame v) :
    FramedWallFactorInjectivity i j
      (pointRepresentation ((N.parameterFunctor χ hP).obj Z).coaction)
      (pointRepresentation c) θ (N.parameterEvaluation hP χ Z)
      (fun f ↦ ∀ p : B →ₐ[ℂ] ℂ, ∀ v,
        f (atPoint (p.comp N.parabolicData.compact.coordinate.toAlgHom) c v) =
          atPoint p Z.coaction (f v)) frame := by
  let S := (N.parameterFunctor χ hP).obj Z
  refine @framedWallFactor_of_evaluation GWall (WithConv (A →ₐ[ℂ] ℂ)) GBlock F S.V Z.V
    _ _ _ _ _ _ _ _ _ i j (pointRepresentation S.coaction)
    (pointRepresentation c) θ (N.parameterEvaluation hP χ Z)
    (fun f ↦ ∀ p : B →ₐ[ℂ] ℂ, ∀ v, f (atPoint (p.comp N.parabolicData.compact.coordinate.toAlgHom) c v) =
       atPoint p Z.coaction (f v)) frame inferInstance a ha
    (N.parameterEvaluation_pointMap_eq_zero hP χ Z hA hspan c) ?_
  intro f p v
  let q := p.comp N.parabolicData.compact.coordinate.toAlgHom
  have hf := LinearMap.congr_fun (f.isIntertwining' (toConv q)) v
  change f (atPoint q c v) = atPoint q S.coaction (f v) at hf
  exact (congrArg (N.parameterEvaluation hP χ Z) hf).trans
    (normalizedEvaluation_atPoint_fixedFibre N hP χ Z hχ p (f v))

end ClassicalFPP.SectionFour
