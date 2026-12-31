import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRelativeDiagonal
import AlgebraicFPP.PlaneOrbitCoefficient

/-! Conjugacy of the small linear subalgebra by every component of the compact Levi. -/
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


variable {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ}
    {ψ : WithConv ((ℂ ⊗[ℝ] H) →ₐ[ℂ] ℂ) →* ℤˣ}

include W hd hc hz hy hb in
theorem relative_orbit (d : TauCeti.Comodule ℂ (H₁) ((ι) → ℂ))
    (L : DiagonalStage N E φ ψ)
    (hc₁ : E.parabolicData.compact.coordinate.comp (v₁) = (v₀))
    (hs : ∀ h, ⁅planeDiagonal (z ∘ b),array d h⁆=0 → ∃ k, h = (a₂) k)
    (ha : ∀ k : Gp B, ∀ t, (i (atPoint k.ofConv N₂.adjoint t)).val =
      array d ((a₂) k) * (i t).val * (array d ((a₂) k))ᵀ)
    (he : ∀ t, F.L (L.v t).val = (U₁).frame.gl (i t).val)
    (hp : ∀ g, array d (L.p g) = (U₁).frame.restrict (array c ((pt (v₁)) g))) :
    ∀ a, ∃ k, L.p ((a₁) a) = (a₂) k ∧
      ∀ t, atPoint a.ofConv (splitLevi P (F.H z)).adjoint (L.v t) =
        L.v (atPoint k.ofConv N₂.adjoint t) := by
  intro a
  have h₁ := nested_points hc₁
  have h₂ := (W.small_stabilizer S c hd hc b hy hb hz (a₁) h₁ _).mp ⟨a,rfl⟩
  obtain ⟨k,hk⟩ := hs (L.p ((a₁) a)) (by rw [hp];exact h₂)
  have hh := hp ((a₁) a)
  rw [hk,h₁] at hh
  have h₃ : ⁅(U₁).frame.gl 1,array c ((pt (v₀)) a)⁆ = 0 := by
    apply S.commutes b hy hb
    rw [←S.gl_grade b y (fun i h ↦ le_antisymm (le_of_not_gt (mt (hb _).mpr h)) (hy i))]
    exact (W.fixes_positive S c hd hc b hy hb _).mp ⟨_,h₁ a⟩
  obtain ⟨h₄,h₅⟩ := (U₁).action_rows _ h₃ (W.preserves_rows c hd ρ.separates hc _).1
  refine ⟨k,hk,fun t ↦ Subtype.ext (F.faithful ?_)⟩
  have h₆ := (W.central_columns (y := z) c hd hc).adjoint a (L.v t)
  have h₇ (x : SRV.elementCentralizer (F.H z)) : (SRV.elementCentralizer (F.H z)).incl x = x.val := rfl
  simp only [LieHom.comp_apply,h₇] at h₆
  rw [h₆,array_pull,he,he,ha,hh]
  exact (U₁).conjugate _ _ h₄ h₅ _

#print axioms relative_orbit
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
