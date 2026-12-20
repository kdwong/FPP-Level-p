import ClassicalFPP.OrdinaryOuterCompactTangent

/-! The parameter-independent compact representation in ordinary induction. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "νSpace" => Module.Dual ℂ G.splitSpace

/-- Every member of the ordinary family has the same compact representation.
The identification is characterized by preserving evaluation at the identity. -/
theorem outer_exists_compactRealization
    (hA : ClassicalFPP.RationalComodule.AlgebraicPointsSeparate A)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : PairModule.{u} J.leviPair) (ν₀ : νSpace) :
    let X (ν : νSpace) := J.data.ordinaryFrom Z ν
    let e (ν : νSpace) := (N).parameterEvaluation P.preservesBracket (J.data.outerSplit.character ν) Z
    ∃ E : ∀ ν : νSpace, (X ν₀).V ≃ₗ[ℂ] (X ν).V,
      (∀ ν, (E ν).toLinearMap.rTensor A ∘ₗ (X ν₀).coact =
        (X ν).coact ∘ₗ (E ν).toLinearMap) ∧
      (∀ ν, (e ν).comp (E ν).toLinearMap = e ν₀) ∧
      ∀ (ν : νSpace) (F : (X ν₀).V →ₗ[ℂ] (X ν).V),
        F.rTensor A ∘ₗ (X ν₀).coact = (X ν).coact ∘ₗ F →
        (e ν).comp F = e ν₀ → F = (E ν).toLinearMap := by
  intro X e
  have hHom (ν w : νSpace) :
      letI := (X ν).coaction
      letI := (X w).coaction
      ∃ f : Hom ℂ A (X ν).V (X w).V,
        (∀ x, e w (f x) = e ν x) ∧
        ∀ f' : Hom ℂ A (X ν).V (X w).V, (∀ x, e w (f' x) = e ν x) → f' = f := by
    let _ := (X ν).coaction
    let _ := (X w).coaction
    let _ : TauCeti.Comodule ℂ O (X ν).V :=
      TauCeti.Comodule.Corestrict (N).parabolicData.compact.coordinate.toCoalgHom
    let _ := Z.coaction
    obtain ⟨F, hF⟩ := J.outer_exists_evaluationEquiv hA hspan Z ν (X ν).coaction
    obtain ⟨H, hH⟩ := J.outer_exists_evaluationEquiv hA hspan Z w (X ν).coaction
    let φ := F (Hom.id ℂ A (X ν).V)
    let f := H.symm φ
    have h : ∀ x, e w (f x) = e ν x := by
      intro x
      rw [← hH, H.apply_symm_apply, hF]
      rfl
    refine ⟨f, h, ?_⟩
    intro f' hg
    apply H.injective
    apply Hom.toLinearMap_injective
    apply LinearMap.ext
    intro x
    change H f' x = H f x
    rw [hH, hH, hg, h]
  choose f hf huniq using hHom
  have hleft (ν : νSpace) : Function.LeftInverse (f ν ν₀) (f ν₀ ν) := by
    let _ := (X ν₀).coaction
    let _ := (X ν).coaction
    have h := huniq ν₀ ν₀ ((f ν ν₀).comp (f ν₀ ν)) (fun x ↦ by
      change e ν₀ (f ν ν₀ (f ν₀ ν x)) = e ν₀ x
      rw [hf, hf])
    have hid := huniq ν₀ ν₀ (Hom.id ℂ A (X ν₀).V) (fun _ ↦ rfl)
    intro x
    exact DFunLike.congr_fun (h.trans hid.symm) x
  have hright (ν : νSpace) : Function.RightInverse (f ν ν₀) (f ν₀ ν) := by
    let _ := (X ν₀).coaction
    let _ := (X ν).coaction
    have h := huniq ν ν ((f ν₀ ν).comp (f ν ν₀)) (fun x ↦ by
      change e ν (f ν₀ ν (f ν ν₀ x)) = e ν x
      rw [hf, hf])
    have hid := huniq ν ν (Hom.id ℂ A (X ν).V) (fun _ ↦ rfl)
    intro x
    exact DFunLike.congr_fun (h.trans hid.symm) x
  let E (ν : νSpace) : (X ν₀).V ≃ₗ[ℂ] (X ν).V := by
    let _ := (X ν₀).coaction
    let _ := (X ν).coaction
    exact LinearEquiv.ofBijective (f ν₀ ν).toLinearMap
      ⟨(hleft ν).injective, (hright ν).surjective⟩
  refine ⟨E, ?_, ?_, ?_⟩
  · intro ν
    let _ := (X ν₀).coaction
    let _ := (X ν).coaction
    exact (f ν₀ ν).map_coact
  · intro ν
    apply LinearMap.ext
    exact hf ν₀ ν
  · intro ν F hF he
    let _ := (X ν₀).coaction
    let _ := (X ν).coaction
    let g : Hom ℂ A (X ν₀).V (X ν).V := ⟨F, hF⟩
    have hg := huniq ν₀ ν g (fun x ↦ LinearMap.congr_fun he x)
    exact congrArg (fun h : Hom ℂ A (X ν₀).V (X ν).V ↦ h.toLinearMap) hg

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
