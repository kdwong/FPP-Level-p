import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedIntegral
import AlgebraicFPP.OppositeCompactFibre
import ClassicalFPP.OrdinaryInductionEvaluation

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀


variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation]
    (K : CompactRealization A₀) (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "par" => T.parabolicData.parabolic
open CategoryTheory.Limits

open ClassicalFPP.Representations

variable (χ₀ : PairCharacter T.parabolicData.parabolicPair)
    (δ : CompactType A₀)
local notation "I₀" => T.parameterFunctor χ₀ hP
local notation "e₀" => T.parameterEvaluation hP χ₀

open MeasureTheory

/-- Evaluation at a compact translate. -/
def translatedEvaluation (Z : ClassicalFPP.Representations.{0} L) (k : K.K) :
    ((I₀).obj Z).V →ₗ[ℂ] Z.V :=
  (e₀ Z).comp (atPoint (K.complexPoints k).ofConv ((I₀).obj Z).coaction)

local notation "evₖ" => translatedEvaluation K T hP χ₀

theorem translatedEvaluation_natural {U Z : ClassicalFPP.Representations.{0} L}
    (i : U ⟶ Z) (k : K.K) (v : ((I₀).obj U).V) :
    evₖ Z k (linearMap ((I₀).map i) v) = linearMap i (evₖ U k v) := by
  let f := (I₀).map i
  have hn := atPoint_natural (K.complexPoints k).ofConv (linearMap f)
    (morphism_intertwines f).2.symm v
  unfold translatedEvaluation
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hn]
  exact LinearMap.congr_fun (T.parameterEvaluation_map hP χ₀ U i) _

/-- The standard integral restricts to the chosen summand on every
regular fibre, also when the exponent is singular for the Weyl group. -/
theorem ordinary_selected_integral
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (F : ClassicalFPP.Representations.{0} L ⥤ ClassicalFPP.Representations.{0} P)
    {Z U : ClassicalFPP.Representations.{0} L} (i : U ⟶ Z)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Aₛ : ℂ → (F.obj Z).V →ₗ[ℂ] ((I₀).obj Z).V)
    (Bₛ : ℂ → (F.obj U).V →ₗ[ℂ] ((I₀).obj U).V)
    (kernel : ℝ → K.K → (F.obj U).V → Ω → U.V)
    (ha : ∀ s : ℝ, 0 < s → ∀ k v (φ : Module.Dual ℂ Z.V),
      φ (evₖ Z k (Aₛ s (linearMap (F.map i) v))) = ∫ x, φ (linearMap i (kernel s k v x)) ∂μ)
    (hb : ∀ s : ℝ, 0 < s → ∀ k v (ψ : Module.Dual ℂ U.V),
      ψ (evₖ U k (Bₛ s v)) = ∫ x, ψ (kernel s k v x) ∂μ)
    (hA : ∀ k v (φ : Module.Dual ℂ Z.V),
      MeromorphicOn (fun z ↦ φ (evₖ Z k (Aₛ z (linearMap (F.map i) v)))) Set.univ)
    (hB : ∀ k v (ψ : Module.Dual ℂ U.V), MeromorphicOn (fun z ↦ ψ (evₖ U k (Bₛ z v))) Set.univ)
    (z : ℂ) (a : F.obj Z ⟶ (I₀).obj Z) (b : F.obj U ⟶ (I₀).obj U)
    (ha₀ : Aₛ z = linearMap a) (hb₀ : Bₛ z = linearMap b)
    (hra : ∀ k v (φ : Module.Dual ℂ Z.V),
      ContinuousAt (fun w ↦ φ (evₖ Z k (Aₛ w (linearMap (F.map i) v)))) z)
    (hrb : ∀ k v (ψ : Module.Dual ℂ U.V),
      ContinuousAt (fun w ↦ ψ (evₖ U k (Bₛ w v))) z) :
    F.map i ≫ a = b ≫ (I₀).map i :=
  selected_integral F (I₀) i μ (evₖ Z) (evₖ U)
    (T.parameterEvaluation_separating_compact_translates hP Z hspan
      K.complexPoints K.separating χ₀)
    (translatedEvaluation_natural K T hP χ₀ i)
    Aₛ Bₛ kernel ha hb hA hB z a b ha₀ hb₀ hra hrb

end ClassicalFPP.SectionThree
