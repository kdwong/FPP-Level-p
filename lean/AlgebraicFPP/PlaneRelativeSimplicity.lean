import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRestrictedCoefficient
import AlgebraicFPP.PlaneRelativeOrbit

/-! Lemma 7.5 for the relative induction from a simple stationary summand. -/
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
local notation "v₁" => rationalStabilizerRestriction P.adjoint (F.H y)
local notation "M₁" => planeDiagonal (y ∘ b)
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f

variable {z : Fin r → ℝ} (hz : ∀ i, i ∉ Set.range b → z i = 0)
local notation "v₀" => rationalStabilizerRestriction P.adjoint (F.H z)


open ParityTensor

variable {H B m : Type} [CommRing H] [HopfAlgebra ℝ H] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing m] [LieAlgebra ℂ m]
    [pr : (splitLevi P (F.H y)).Presentation] [ps : (splitLevi P (F.H z)).Presentation]
    {N₁ : GKCoordinates (ℂ ⊗[ℝ] H) (SRV.elementCentralizer (planeDiagonal (y ∘ b)))}
    [N₁.Presentation] {N₂ : GKCoordinates B m} [N₂.Presentation]
    {N : NormalizedData N₁ N₂}
    {E : NormalizedData (splitLevi P (F.H y)) (splitLevi P (F.H z))}
    {i : m →ₗ⁅ℂ⁆ SRV.elementCentralizer (planeDiagonal (y ∘ b))}
    {Y : SRV.elementCentralizer (planeDiagonal (y ∘ b))}

local notation "R₁" => W.linearSummand S b hy hb


variable {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ}
    {ψ : WithConv ((ℂ ⊗[ℝ] H) →ₐ[ℂ] ℂ) →* ℤˣ}


open Representations SectionSeven.Orientation
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700


variable {x : Fin r → ℝ} [pm : (splitLevi P (F.H x)).Presentation]
    (Z₀ : Representations.{0} (splitLevi P (F.H x))) (Z : Representations.{0} N₂)

local notation "v₂" => rationalStabilizerRestriction P.adjoint (F.H x)


variable {J₀ : NormalizedData (splitLevi P (F.H z)) (splitLevi P (F.H x))}
    (e : ∀ i, x (b i) = z (b i))
    (A₀ : LinearColumns b N i z φ ψ)
    (C₀ : PlaneRestrictionData S c b A₀ Z₀ Z)
    (hzx : SRV.elementCentralizer (F.H x) ≤ SRV.elementCentralizer (F.H z))
    (hyz : SRV.elementCentralizer (F.H z) ≤ SRV.elementCentralizer (F.H y))

local notation "JX" => (J₀.parameterFunctor (zeroTwist J₀) ps.preservesBracket).obj Z₀


variable {k : Fin n → ℕ}

include C₀ hd hc hz e in
theorem simple_relative
    (linear : LinearInduction k (y ∘ b) N Z φ ψ)
    (pos : ∀ a, 2 ≤ k a)
    (lift : (U₁).Simultaneous c)
    (hJ : J₀.parabolicData.compact.coordinate.comp (v₀) = (v₂))
    (meets : J₀.MeetsCompact)
    (JH : SRV.elementCentralizer (F.H z)) (hH : JH.val = F.H x)
    (hT : Graded J₀ JH (LieSubalgebra.inclusion hzx))
    (hE : E.parabolicData.compact.coordinate.comp (v₁) = (v₀))
    (T : Graded N Y i) (U : Graded E ((R₁).embed Y) (LieSubalgebra.inclusion hyz))
    (hF : E.MeetsCompact)
    (ho : Function.Surjective E.parabolicData.compact.coordinate)
    (X : Representations.{0} (splitLevi P (F.H z)))
    (f : X ⟶ (JX)) (hi : Function.Injective (linearMap f))
    (hX : X.IsIrreducible) :
    ((E.parameterFunctor (zeroTwist E) pr.preservesBracket).obj X).IsIrreducible := by
  obtain ⟨L,hv,hp,hr⟩ := W.relative_diagonal S c hd hc b hy hb hz A₀.K A₀.d φ ψ A₀.faithful
    A₀.image A₀.determinant linear.det.val linear.large lift hE A₀.sign
    (fun k ↦ (A₀.small _).mpr ⟨k,rfl⟩) T U A₀.large_action A₀.skew
  have he (t) : F.L (L.v t).val = (U₁).frame.gl (i t).val := by
    have h : (L.v t).val = ((R₁).embed (i t)).val := congrArg Subtype.val (hv t)
    rw [h]
    exact W.summand_map S b hy hb _
  have hab := W.relative_orbit S c hd hc b hy hb hz A₀.d L hE
    (fun h ↦ (A₀.small h).mp) A₀.small_action he hp
  obtain ⟨D₀⟩ := L.stationary_coefficient Z X J₀ Z₀ ps.preservesBracket f hi meets C₀.rmap C₀.inj
    (fun a k h h' ↦ W.coefficient_compact S c hd hc b Z₀ Z e A₀ C₀ hJ a k (hr a k h h'))
    (fun z ↦ W.coefficient_action S c b hy hb Z₀ Z e A₀ C₀ hzx hyz JH hH hT z _ (hv z)) hab
  exact linear.stage pos L X D₀ hF ho U.onto hX

#print axioms simple_relative
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
