import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCentralColumns
import AlgebraicFPP.PlaneSpecialProjection
import AlgebraicFPP.PlaneFactorDiagonal
import AlgebraicFPP.PlaneLinearSummand

/-! The simultaneous determinant kernel in the relative orthogonal induction. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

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
local notation "B₁" => rationalStabilizerCoordinate P.adjoint (F.H y)
local notation "v₁" => rationalStabilizerRestriction P.adjoint (F.H y)
local notation "M₁" => planeDiagonal (y ∘ b)
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f

variable {z : Fin r → ℝ} (hz : ∀ i, i ∉ Set.range b → z i = 0)
local notation "B₀" => rationalStabilizerCoordinate P.adjoint (F.H z)
local notation "v₀" => rationalStabilizerRestriction P.adjoint (F.H z)


open ParityTensor

theorem nested_points {A₁ B₂ C₂ : Type} [CommRing A₁] [HopfAlgebra ℂ A₁]
    [CommRing B₂] [HopfAlgebra ℂ B₂] [CommRing C₂] [HopfAlgebra ℂ C₂]
    {a : A₁ →ₐc[ℂ] B₂} {j : B₂ →ₐc[ℂ] C₂} {b : A₁ →ₐc[ℂ] C₂}
    (h : j.comp a = b) (g : Gp C₂) : (pt a) ((pt j) g) = (pt b) g := by
  subst b
  rfl

variable {H B m : Type} [CommRing H] [HopfAlgebra ℝ H] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing m] [LieAlgebra ℂ m]
    [pr : (splitLevi P (F.H y)).Presentation] [ps : (splitLevi P (F.H z)).Presentation]
    {N₁ : GKCoordinates (ℂ ⊗[ℝ] H) (SRV.elementCentralizer (planeDiagonal (y ∘ b)))}
    [N₁.Presentation] {N₂ : GKCoordinates B m} [N₂.Presentation]
    {N : NormalizedData N₁ N₂}
    {E : NormalizedData (splitLevi P (F.H y)) (splitLevi P (F.H z))}
    {i : m →ₗ⁅ℂ⁆ SRV.elementCentralizer (planeDiagonal (y ∘ b))}
    {j : SRV.elementCentralizer (F.H z) →ₗ⁅ℂ⁆ SRV.elementCentralizer (F.H y)}
    {Y : SRV.elementCentralizer (planeDiagonal (y ∘ b))}

local notation "H₁" => ℂ ⊗[ℝ] H
local notation "R₁" => W.linearSummand S b hy hb
local notation "a₁" => pointPullback E.parabolicData.compact.coordinate
local notation "a₂" => pointPullback N.parabolicData.compact.coordinate

include hd hc hz in
theorem relative_diagonal (K : ABPTV.CompactRealization H)
    (d : TauCeti.Comodule ℂ (H₁) ((ι) → ℂ))
    (φ : (Gp B) →* ℤˣ) (ψ : (Gp (H₁)) →* ℤˣ)
    (hi : Function.Injective (array d))
    (hs : ∀ N', (∃ h, array d h = N') ↔ N'ᵀ*N'=1 ∧ ⁅M₁,N'⁆=0)
    (ht : ∀ h, (array d h).det = signValue (ψ h))
    (t : H₁) (ht' : ∀ h : Gp (H₁), h.ofConv t = signValue (ψ h))
    (lift : (U₁).Simultaneous c)
    (hc₁ : E.parabolicData.compact.coordinate.comp (v₁) = (v₀))
    (hf : ∀ k, ψ ((a₂) k) = φ k)
    (hf₁ : ∀ k, ⁅planeDiagonal (z ∘ b),array d ((a₂) k)⁆=0)
    (T : Graded N Y i) (U : Graded E ((R₁).embed Y) j)
    (ha : ColumnAction N₁ (SRV.elementCentralizer (M₁)).incl d)
    (hskew : ∀ D, (deriv d D)ᵀ = -deriv d D) :
    ∃ L : DiagonalStage N E φ ψ,
      (∀ Z, j (L.v Z) = (R₁).embed (i Z)) ∧
      (∀ g, array d (L.p g) = (U₁).frame.restrict (array c ((pt (v₁)) g))) ∧
      ∀ a k, L.p ((a₁) a) = (a₂) k → L.R.q ((a₁) a) = 1 →
       array c ((pt (v₀)) a) = (U₁).along (array d ((a₂) k)) ∧
         (U₁).SpecialPoint c ((pt (v₀)) a) := by
  obtain ⟨p,hp,V,hV⟩ := W.special_projection S c hd hc b hy hb K d ψ hi hs ht t ht' lift
  have h₁ := nested_points hc₁
  have h₂ (u k) (e : p u = (a₂) k) : ∃ a, (a₁) a = u := by
    apply (W.small_stabilizer S c hd hc b hy hb hz (a₁) h₁ u).mpr
    rw [←hp,e]
    exact hf₁ k
  have h₃ := W.central_columns (y := y) c hd hc
  have h₄ (u : Gp (B₁)) (e : V.q u = 1) :
      array (corestrictRationalComodule (v₁).toCoalgHom c) u = (U₁).along (array d (p u)) := by
    rw [array_pull]
    exact (hV u e).1
  let L := (R₁).diagonal (U₁) V h₄ hf h₂ T U ha h₃
    (fun _ _ e ↦ Subtype.ext (F.faithful e)) (W.summand_map S b hy hb) hskew
  refine ⟨L,(R₁).small_apply T U,hp,?_⟩
  intro a k h he
  change p _ = _ at h
  rw [←h₁ a,←h]
  exact hV _ he

#print axioms relative_diagonal
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
