import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryPolynomialReturn
import AlgebraicFPP.InductionStageCommonScalar

/-! Transfer of a strict sign from the angular line to the selected subquotient. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}
open Representations Polynomial TauCeti.UniversalEnvelopingAlgebra
local notation:max "E₀" m:arg => envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m
local notation:max "j₀" m:arg => envelopingPBWEmbedding P R.preservesBracket R.separates R.adjoint_differential m
local notation "Res" => P.compactRestrictionFunctor
local notation "K₀" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
variable [FiniteDimensional ℂ g] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {S : InductionStage P B} {Y : Representations.{0} S.ambientPair} {n : ℕ}
  {m : ℕ} {P' : ℝ[X]} {u : (Fin (p+q)) → (Fin (p+q)) → (envelopingPBWPair P R.preservesBracket R.separates R.adjoint_differential m).V}
local notation:max "HomK" τ:arg X:arg => ((τ).tangentObject P ⟶ (Res).obj (X))
local notation:max "Act" m:arg f:arg => S.compactHom_envelopingPBWAction m f

theorem negative_of_weighted_return {X : Representations.{0} P}
    [Nontrivial (Vᶜ τ)]
    (H : X.InvariantHermitianForm F.conjugation)
    (f : HomK τ X) (f' : HomK τ ((S.derived n).obj Y))
    (hcommon : S.CommonScalar ((S.derived n).obj Y) X τ f' f)
    (G : PositiveForm (Vᶜ τ)) (Q : PositiveForm (Vᶜ σ))
    (hG : ∀ x y, G.form x y = H.toForm (linearMap f x) (linearMap f y))
    (hb : C.CompactCoefficients τ σ b)
    (hc : C.CompactCoefficients σ τ (reverseAdjoint b G Q))
    (hs : Supported b (raisedRow p q r))
    {x : Vᶜ τ} {φ : Module.Dual ℂ (Vᶜ τ)}
    {w : Fin d.length → Fin d.length → ℝ}
    (hproj : ∀ u v l m, φ (b l m (reverseAdjoint b G Q v u x)) =
      if u = l ∧ v = m then
        if raisedRow p q r u = true ∧ raisedRow p q r v = false then
          (w (d.coordinateBlock v) (d.coordinateBlock u) : ℂ) else 0
      else 0)
    (hφ : φ x = 1) (v : Y.V) (hf : S.ScalarEvaluation Y n τ f' (φ.smulRight v))
    (P' : ℝ[X]) (hp : ∀ z : ℂ, UniversalEnvelopingAlgebra.lift ℂ Y.action
      (-weightedProduct C d r w P') v = z • v → z.re < 0) :
    ∃ t : HomK σ X, ∃ y, (H.toForm (linearMap t y) (linearMap t y)).re < 0 := by
  obtain ⟨m,u,hu⟩ := C.polynomial_pbw P'
  obtain ⟨β,hβ⟩ := hb.tensor P' m u hu
  obtain ⟨γ,hγ⟩ := hc.tensor P' m u hu
  obtain ⟨z,hz,hz'⟩ := hcommon m σ β γ
  have hval := return_value hproj hφ v f' hf hu hβ hγ z hz
  have hpos : 0 < z.re := by
    have hn := hp (-z) (by rw [map_neg,LinearMap.neg_apply,hval,neg_smul])
    rw [Complex.neg_re] at hn
    exact neg_lt_zero.mp hn
  let t := β ≫ Act m f
  let E := C.evaluatedEntries X.action P'
  have h₁ : linearMap t = entryAction b E (linearMap f) :=
    polynomial_multiplicity hu hβ S X f
  have h₂ : linearMap (γ ≫ Act m t) = entryAction (reverseAdjoint b G Q) E (linearMap t) :=
    polynomial_multiplicity hu hγ S X t
  change γ ≫ Act m t = z • f at hz'
  rw [hz',linearMap_smul,h₁] at h₂
  obtain ⟨y,hy⟩ := C.negative_of_positive_scalar G Q H (linearMap f)
    hG hs P' z hpos h₂.symm
  refine ⟨t,y,?_⟩
  rw [h₁]
  exact hy

end UnitaryMatrixCoordinates

end ClassicalFPP
