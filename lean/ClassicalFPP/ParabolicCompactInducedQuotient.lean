import ClassicalFPP.ParabolicCompactPBWPairFiltration
import ClassicalFPP.RelativeInductionProjectiveDimension

noncomputable section

open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open TauCeti.Comodule TauCeti.UniversalEnvelopingAlgebra Module

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section RelativeCoordinates

variable {B p D : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing p] [LieAlgebra ℂ p] [AddCommGroup D] [Module ℂ D]
  (c : LieSubalgebra ℂ p) (Pp : GKCoordinates B p) [Pp.Presentation] (L : GKCoordinates B c) [L.Presentation]
  (hp : EnvelopingCoaction.PreservesBracket Pp.adjoint)
  (hc : (c.incl.toLinearMap.rTensor B).comp L.adjoint.coact = Pp.adjoint.coact.comp c.incl.toLinearMap)
  (hi : c.incl.comp L.inclusion = Pp.inclusion)
  (hder : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Pp.adjoint.coact x) =
    ⁅Pp.inclusion t, x⁆)
  {I J K : Type u} [LinearOrder I] [LinearOrder K]
  (A : Submodule ℂ p) (hA : IsCompl A c.toSubmodule)
  (bA : Basis I ℂ A) (bc : Basis K ℂ c)

local notation "Ind" => lieInductionFunctor c Pp L hp hc hi hder
local notation "Res" => restrictLieFunctor c.incl hi hc
local notation:max "m" a:arg => pbwMonomial ℂ p (fun i ↦ (bA i : p))
  (Multiset.sort (Finsupp.toMultiset a) (· ≤ ·))

/-- If multiplication by the relative parabolic monomials gives all the
ordered coordinates of a target joint module, the canonical extension
from its inducing coefficient is an isomorphism of joint modules. -/
def inducedIsoOfProductPBW (S : Representations.{u} L) (Y : Representations.{u} Pp)
    (f : S ⟶ (Res).obj Y)
    (e₀ : S.V ≃ₗ[ℂ] (J →₀ D)) (e₁ : Y.V ≃ₗ[ℂ] (((I →₀ ℕ) × J) →₀ D))
    (h : ∀ (a : I →₀ ℕ) (b : J) (v : D),
      e₁ (UniversalEnvelopingAlgebra.lift ℂ Y.action (m a)
        (linearMap f (e₀.symm (Finsupp.single b v)))) = Finsupp.single (a, b) v) :
    (Ind).obj S ≅ Y := by
  let E := lieInducedHomEquiv c Pp L hp hc hi hder S Y
  let F := E.symm f
  have hf (w : S.V) :
      linearMap F (compactLieInducedGenerator c S.action w) = linearMap f w := by
    have he := E.apply_symm_apply f
    exact congrArg (fun j : S ⟶ (Res).obj Y ↦ linearMap j w) he
  refine isoOfBijective F ?_
  obtain ⟨G, hG, _⟩ := exists_compactLieInduced_PBW_equiv c S.action A hA bA bc
  let H : compactLieInducedModule c S.action ≃ₗ[ℂ] (((I →₀ ℕ) × J) →₀ D) :=
    G.trans ((Finsupp.mapRange.linearEquiv e₀).trans (Finsupp.curryLinearEquiv ℂ).symm)
  let P : (((I →₀ ℕ) × J) →₀ D) →ₗ[ℂ] (((I →₀ ℕ) × J) →₀ D) :=
    e₁.toLinearMap.comp ((linearMap F).comp H.symm.toLinearMap)
  have hP : P = LinearMap.id := by
    classical
    apply Finsupp.lhom_ext
    rintro ⟨a,b⟩ v
    let w := e₀.symm (Finsupp.single b v)
    have hcoord : H ((m a) • compactLieInducedGenerator c S.action w) =
        Finsupp.single (a, b) v := by
      change (Finsupp.curryLinearEquiv ℂ).symm
        ((Finsupp.mapRange.linearEquiv e₀) (G ((m a) • compactLieInducedGenerator c S.action w))) = _
      rw [hG, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single, e₀.apply_symm_apply]
      ext ⟨a', b'⟩
      rw [Finsupp.curryLinearEquiv_symm_apply_apply]
      by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]
    have hn := enveloping_action_natural (linearMap F) (morphism_intertwines F).1 (m a)
      (compactLieInducedGenerator c S.action w)
    have hgen := lift_induced_action c L hp hc hi hder S (m a)
      (compactLieInducedGenerator c S.action w)
    have hy := ((congrArg H.symm hcoord.symm).trans
      (H.symm_apply_apply _)).trans hgen.symm
    have him := ((congrArg (linearMap F) hy).trans hn).trans
      (congrArg (UniversalEnvelopingAlgebra.lift ℂ Y.action (m a)) (hf w))
    exact (congrArg e₁ him).trans (h a b v)
  have hFH : linearMap F = (H.trans e₁.symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply e₁.injective
    have hh := LinearMap.congr_fun hP (H x)
    change e₁ (linearMap F (H.symm (H x))) = H x at hh
    exact (congrArg (fun y ↦ e₁ (linearMap F y)) (H.symm_apply_apply x)).symm.trans
      (hh.trans (e₁.apply_symm_apply (H x)).symm)
  exact (congrArg (fun T : compactLieInducedModule c S.action →ₗ[ℂ] Y.V ↦ Function.Bijective T)
    hFH).mpr (H.trans e₁.symm).bijective

end RelativeCoordinates

end ClassicalFPP.RationalInduction
