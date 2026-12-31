import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAngularBottom
import AlgebraicFPP.PlaneExchangeLowest
import AlgebraicFPP.PlaneEndLowest
import AlgebraicFPP.PlaneRootDetection

/-! Full compact types in an ordinary module and their weights on the inducing torus. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneRotation
open PlaneInduction
open CompactPlane TauCeti.Comodule
variable {r : ℕ} {l : Fin r → ℕ}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]

/-- A compact representation with the indicated weight bounds occurs
in the induced module. All weights are considered. Only integral
values will have a nonzero projection to the discrete coefficient. -/
def Spectrum (Z : Representations.{0} A₀)
    (R : Fin r → AlgebraicGroupLieAlgebra ℂ A) (S : Set (Fin r → ℤ)) : Prop :=
  letI := Z.coaction
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (_ : FiniteDimensional ℂ Y)
    (c : TauCeti.Comodule ℂ A Y),
    letI := c
    (∃ p : Hom ℂ A Y Z.V, p ≠ 0) ∧
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (f : Y →ₗ[ℂ] W), f ≠ 0 →
      ∃ (q : Fin r → ℂ) (v : Y), f v ≠ 0 ∧
        (∀ n, rowAction c (tangentFunctional A (R n)) v = q n • v) ∧
        ∀ z : Fin r → ℤ, (∀ n, q n = z n) → z ∈ S

variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)
    (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))
local notation "R" => F₀.parabolicData.compact.tangent ∘ T

theorem visible_of_spectrum (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1)
    (hs : Strings l (T₁)) {S : Set (Fin r → ℤ)}
    (hc : Spectrum (J₀) (R) S) : ∃ z ∈ S, Visible (T₁) z := by
  let _ := (J₀).coaction
  obtain ⟨Y,_,_,_,c,⟨p,hp⟩,h⟩ := hc
  let _ := c
  let f := (ev₀).comp p.toLinearMap
  have hf : f ≠ 0 := by
    intro hz
    exact hp (Hom.ext (zero_of_fibre c F₀ hb χ D hF p (fun v ↦ LinearMap.congr_fun hz v)))
  obtain ⟨q,v,hv,hq,hh⟩ := h f hf
  obtain ⟨a,n,L,hL,hL'⟩ := hs (f v) hv
  have he (k) : (T₁) k (f v) = q k • (f v) := by
    dsimp only [f,LinearMap.comp_apply]
    rw [PlaneInduction.rotation F₀ hb χ D hχ (T k),
      DFunLike.congr_fun F₀.parabolicData.compact.inclusion_eq (T k),
      LieHom.comp_apply,(J₀).differential]
    exact (congrArg (ev₀) (differential_natural _ p v)).trans
      ((congrArg f (hq k)).trans (map_smul f _ _))
  have eq (k) : q k = (stringWeight l a n k:ℂ) := by
    have e := hL' k (f v)
    rw [he,map_smul] at e
    exact smul_left_injective ℂ hL e
  exact ⟨_,hh _ eq,f v,hv,fun k ↦ by rw [he,eq]⟩

#print axioms visible_of_spectrum
end PlaneRotation
end ClassicalFPP.SectionSeven
