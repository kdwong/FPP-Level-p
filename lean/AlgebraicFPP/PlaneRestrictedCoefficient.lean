import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiscreteRestriction

/-! The restriction to the paired planes under ordinary induction on the zero face. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}


namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (S : Signed R Q 1)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J → ℂ))
    (hd : ∀ D, deriv c D = F.L (P.inclusion D))

variable [ρ : P.pairCoordinates.Presentation]
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)


variable {n : ℕ} (b : Fin n ↪ Fin r)
    {y : Fin r → ℝ} (hy : ∀ i, 0 ≤ y i) (hb : ∀ i, i ∈ Set.range b ↔ 0 < y i)
local notation "ι" => Fin n × Bool
local notation "U₁" => (S.onList b).pair
local notation "M₁" => planeDiagonal (y ∘ b)
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f

variable {z : Fin r → ℝ} (hz : ∀ i, i ∉ Set.range b → z i = 0)
local notation "B₀" => rationalStabilizerCoordinate P.adjoint (F.H z)
local notation "v₀" => rationalStabilizerRestriction P.adjoint (F.H z)


open ParityTensor

variable {H B m : Type} [CommRing H] [HopfAlgebra ℝ H] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing m] [LieAlgebra ℂ m]
    [ps : (splitLevi P (F.H z)).Presentation]
    {N₁ : GKCoordinates (ℂ ⊗[ℝ] H) (SRV.elementCentralizer (planeDiagonal (y ∘ b)))}
    [N₁.Presentation] {N₂ : GKCoordinates B m} [N₂.Presentation]
    {N : NormalizedData N₁ N₂}
    {i : m →ₗ⁅ℂ⁆ SRV.elementCentralizer (planeDiagonal (y ∘ b))}

local notation "H₁" => ℂ ⊗[ℝ] H
local notation "R₁" => W.linearSummand S b hy hb
local notation "a₂" => pointPullback N.parabolicData.compact.coordinate


variable {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ}
    {ψ : WithConv ((ℂ ⊗[ℝ] H) →ₐ[ℂ] ℂ) →* ℤˣ}


open Representations SectionSeven.Orientation
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700


variable {x : Fin r → ℝ} [pm : (splitLevi P (F.H x)).Presentation]
    (Z₀ : Representations.{0} (splitLevi P (F.H x))) (Z : Representations.{0} N₂)

local notation "v₂" => rationalStabilizerRestriction P.adjoint (F.H x)
local notation "B₂" => rationalStabilizerCoordinate P.adjoint (F.H x)


variable {J₀ : NormalizedData (splitLevi P (F.H z)) (splitLevi P (F.H x))}
    (e : ∀ i, x (b i) = z (b i))
    (A₀ : LinearColumns b N i z φ ψ)
    (C₀ : PlaneRestrictionData S c b A₀ Z₀ Z)
    (hzx : SRV.elementCentralizer (F.H x) ≤ SRV.elementCentralizer (F.H z))
    (hyz : SRV.elementCentralizer (F.H z) ≤ SRV.elementCentralizer (F.H y))

local notation "a₀" => pointPullback J₀.parabolicData.compact.coordinate

theorem inject_point {R T : Type} [CommRing R] [HopfAlgebra ℂ R] [CommRing T] [HopfAlgebra ℂ T]
    {v : R →ₐc[ℂ] T} (hv : Function.Surjective v) : Function.Injective (pt v) := by
  intro p q h
  apply WithConv.ext
  ext t
  obtain ⟨r,rfl⟩ := hv t
  exact AlgHom.congr_fun (congrArg WithConv.ofConv h) r

include W hd hc e C₀ in
theorem coefficient_compact (hJ : J₀.parabolicData.compact.coordinate.comp (v₀) = (v₂))
    (a : Gp (B₀)) (k : Gp B)
    (hk : array c ((pt (v₀)) a) = (U₁).along (array A₀.d ((a₂) k)) ∧
         (U₁).SpecialPoint c ((pt (v₀)) a)) :
    ∃ w, (a₀) w = a ∧ ∀ v,
      C₀.rmap (atPoint w.ofConv Z₀.coaction v) =
        (atPoint k.ofConv Z.coaction).rTensor C₀.U (C₀.rmap v) := by
  obtain ⟨w,hw⟩ := W.stationary_compact S c hd hc b e a _ hk.1
  exact ⟨w,inject_point (rationalStabilizerRestriction_surjective _ _) ((nested_points hJ w).trans hw),
    C₀.point w k (hw.symm ▸ hk.2) (by rw [hw,hk.1])⟩

include e C₀ in
theorem coefficient_action
    (JH : SRV.elementCentralizer (F.H z)) (hH : JH.val = F.H x)
    (hJ : Graded J₀ JH (LieSubalgebra.inclusion hzx))
    (z₁ : m) (X : SRV.elementCentralizer (F.H z))
    (he : LieSubalgebra.inclusion hyz X = (R₁).embed (i z₁)) :
    ∃ t : J₀.parabolicData.parabolic, t.val = X ∧ J₀.halfDensity.differential t = 0 ∧
      ∀ v, C₀.rmap (Z₀.action (J₀.parabolicData.projection t) v) =
        (Z.action z₁).rTensor C₀.U (C₀.rmap v) := by
  obtain ⟨t,ht,ho,ht'⟩ := W.stationary_trace S b hy hb e JH hH hJ hyz X (i z₁) he
  refine ⟨t,ht,ho,C₀.action _ z₁ ?_⟩
  have h₀ : (J₀.parabolicData.projection t).val = X.val := congrArg Subtype.val ht'
  have h₁ : X.val = ((R₁).embed (i z₁)).val := congrArg Subtype.val he
  rw [h₀,h₁]
  exact W.summand_map S b hy hb (i z₁)

#print axioms coefficient_compact
#print axioms coefficient_action
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
