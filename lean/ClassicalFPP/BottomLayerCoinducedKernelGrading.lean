import ClassicalFPP.OppositeInducedBottomGrading
import ClassicalFPP.NormalizedOppositeHermitianFactorization
import ClassicalFPP.RationalScalarCoordinates
import ClassicalFPP.GradedKernelCoinvariants

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv Langlands.RealCoveringGroups LieAlgebra
open ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (Z : Representations.{u} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)
local notation "IV" => compactLieInducedModule Q.oppositeParabolic ((L).action.comp Q.oppositeLeviProjection)
private abbrev normalizedObject : Representations.{u} Q.ambientPair := Q.normalizedCoinduced.{u, u, u} Z

local notation "X" => normalizedObject Q Z
local notation "S" => Q.oppositeInducedCompactSubmodule hC Z
local notation "Y" => (S).asGK
local notation "Res" => restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
  (Q.compactLieAtLeviGroup_adjoint hC)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic ((L).action.comp Q.oppositeLeviProjection)
local notation "η" => Q.normalizedOppositeToCoinduced Z

/-- Inclusion of the compactly generated inducing coefficient, followed by
the canonical morphism to normalized parabolic coinduction. -/
abbrev compactBottomLayerCoefficientToCoinduced : Y ⟶ (Res).obj X :=
  ofMap (S).inclusion (S).inclusion_intertwines ≫ (Res).map η

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4500 in
set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the normalized bottom-layer coefficient map has strictly
larger grading than the inducing coefficient. -/
theorem compactBottomLayerCoefficientToCoinduced_kernel_grading
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤))
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v) :
    letI := (Y).coaction
    letI : TauCeti.Comodule ℂ B ((Res).obj (X)).V := ((Res).obj (X)).coaction
    let f := Representations.toComoduleHom (morphism_intertwines (Q.compactBottomLayerCoefficientToCoinduced hC Z))
    let K := LinearMap.ker f.toLinearMap
    letI : TauCeti.Comodule ℂ B K := (RationalComodule.kernel f).instComodule
    let A₀ : Module.End ℂ K := coactComponent (tangentFunctional B t)
    (⨆ a : ℂ, A₀.eigenspace a) = ⊤ ∧
      ∀ a : ℂ, a.re ≤ s.re → A₀.eigenspace a = ⊥ := by
  let _ := (I).coaction
  let _ := (Y).coaction
  let _ : TauCeti.Comodule ℂ B ((Res).obj (X)).V := ((Res).obj (X)).coaction
  let f := Representations.toComoduleHom (morphism_intertwines (Q.compactBottomLayerCoefficientToCoinduced hC Z))
  let K := LinearMap.ker f.toLinearMap
  letI : TauCeti.Comodule ℂ B K := (RationalComodule.kernel f).instComodule
  let A₀ : Module.End ℂ K := coactComponent (tangentFunctional B t)
  obtain ⟨J, deg, E, h₀, hpos, hj, hd⟩ := Q.exists_oppositeInducedGrading (L).action s hs
  let i : Hom ℂ B (Y).V (I).V :=
    ⟨(S).inclusion, (S).inclusion_intertwines.2.symm.trans
      (congrArg (fun c : (I).V →ₗ[ℂ] (I).V ⊗[ℂ] B ↦ c.comp (S).inclusion)
        (restrictLieFunctor_coact P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
          (Q.compactLieAtLeviGroup_adjoint hC) (I)))⟩
  let k := CompactHecke.rationalKernelInclusion f
  let g := i.comp k
  have hg : Function.Injective g.toLinearMap := Subtype.val_injective.comp Subtype.val_injective
  have he (x : K) (α : J →₀ ℕ) :
      E (g (A₀ x)) α = (s + deg α) • E (g x) α := by
    have h := differential_natural t g x
    change coactComponent (tangentFunctional B t) (g x) = g (A₀ x) at h
    have hG := LinearMap.congr_fun ((I).differential t) (g x)
    change (I).action (Q.ambientPair.inclusion t) (g x) =
      coactComponent (tangentFunctional B t) (g x) at hG
    rw [ht, h] at hG
    let x' : IV := g x
    let y' : IV := g (A₀ x)
    have hG' : UniversalEnvelopingAlgebra.ι ℂ (Q.grading : 𝔤) • x' = y' := hG
    exact (congrArg (fun m : IV ↦ E m α) hG'.symm).trans (hd x' α)
  constructor
  · let F : K →ₗ[ℂ] ((J →₀ ℕ) → Z.V) :=
      LinearMap.pi fun α ↦ (Finsupp.lapply α).comp (E.toLinearMap.comp g.toLinearMap)
    have hF : Function.Injective F := fun x y h ↦ hg (E.injective (Finsupp.ext (congrFun h)))
    exact eigenspaces_eq_top_of_scalar_coordinates t F hF (fun α ↦ s + deg α) he
  · intro a ha
    apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot ℂ).mpr
    have hax := Module.End.mem_eigenspace_iff.mp hx
    let v := E (g x) 0
    have hgen : g x = j v := by
      apply E.injective
      rw [hj]
      apply Finsupp.ext
      intro α
      by_cases hα : α = 0
      · subst α
        exact Finsupp.single_eq_same.symm
      · have h := he x α
        rw [hax, map_smul, map_smul, Finsupp.smul_apply] at h
        have hne : a - (s + deg α) ≠ 0 := by
          intro h
          have hr := congrArg Complex.re (sub_eq_zero.mp h)
          rw [Complex.add_re] at hr
          linarith [hpos α hα]
        have hz : (a - (s + deg α)) • E (g x) α = 0 := by rw [sub_smul, h, sub_self]
        rw [Finsupp.single_eq_of_ne hα]
        exact (smul_eq_zero.mp hz).resolve_left hne
    have hz : Representations.linearMap η (g x) = 0 := x.property
    rw [hgen] at hz
    have hv : v = 0 := by
      have hε := LinearMap.congr_fun (Q.normalizedOppositeToCoinduced_counit Z) (j v)
      change Q.normalizedCoinductionCounit Z (Representations.linearMap η (j v)) =
        Q.comparisonCounit (L) (j v) at hε
      rw [hz, map_zero, Q.comparisonCounit_generator] at hε
      exact hε.symm
    apply hg
    change g x = g 0
    exact hgen.trans ((congrArg (j) hv).trans ((map_zero (j)).trans (map_zero g).symm))

end ClassicalFPP.ProperThetaStableParabolic
