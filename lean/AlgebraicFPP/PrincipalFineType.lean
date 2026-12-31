import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalStabilizer
import AlgebraicFPP.PrincipalCharacterOne
import AlgebraicFPP.SignatureLinePlanes

/-! The fine inducing representation for a split spin principal series. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
open Langlands.HarishChandra
section
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (P : CartanPair A g) [P.pairCoordinates.Presentation] (H : ℂ ⊗[ℝ] g)
  [pc : (splitLevi P H).Presentation]

/-- A simple summand of the restricted compact type, extended trivially
on the split Lie algebra. -/
def FineRestriction (μ : CompactType A) (Z : Representations.{0} (splitLevi P H)) : Prop :=
  let R := fun k : rationalStabilizerCoordinate P.adjoint H →ₐ[ℂ] ℂ ↦
    atPoint (k.comp (rationalStabilizerRestriction P.adjoint H).toAlgHom) μ.action
  let S := fun k : rationalStabilizerCoordinate P.adjoint H →ₐ[ℂ] ℂ ↦ atPoint k Z.coaction
  (∀ X, Z.action X = 0) ∧
  (∀ M : Submodule ℂ Z.V, (∀ i x, x ∈ M → S i x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
    ∃ e : Z.V →ₗ[ℂ] (Fin μ.dim → ℂ), e ≠ 0 ∧ ∀ i x, e (S i x) = R i (e x)
end

namespace OrthogonalAxes

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [R : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {c d : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (c+d) c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes c d


open RealFrame CompactFactor
variable (M : LineAxes P hθ f) (q : Grade c)
local notation "col" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "D₀" => signaturePlane P hθ f
local notation "H₀" => M.F.H q.val
local notation "E₀" p:arg => P.inclusion ((D₀) p)
local notation "J₁" p:arg => skewUnit (f.axis (planeStart p)) (f.axis (planeEnd p))


theorem fine_character (hp : HasSignatureAction P)
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x=x → x=0 ∨ x=1)
    (hC : 0 < c) (hd : d ≤ 1)
    [pc : (splitLevi P (H₀)).Presentation]
    {μ : CompactType A} {allowed : CompactType A → Prop}
    (hframe : SpinLinePlanes P hθ f μ allowed)
    (Z : Representations.{0} (splitLevi P (H₀)))
    (hγ : FineRestriction P (H₀) μ Z) : finrank ℂ Z.V = 1 := by
  obtain ⟨V,g,m,hV,r,σ,hr,⟨F,G₀,z,w,hz,hw,hμ,hσ⟩,_⟩ := hframe
  obtain ⟨_,hS,e,hne,he⟩ := hγ
  refine on_paired_axes (signaturePlane P hθ f) μ.action F G₀ z w hC hd hz hw hμ
    (I := rationalStabilizerCoordinate P.adjoint (H₀) →ₐ[ℂ] ℂ)
    (fun k ↦ atPoint (k.comp (rationalStabilizerRestriction P.adjoint (H₀)).toAlgHom) μ.action)
    (fun k ↦ atPoint k Z.coaction) hS e hne he ?_
  intro k i j h
  let p := k.comp (rationalStabilizerRestriction P.adjoint (H₀)).toAlgHom
  obtain ⟨s,hs,h₁,h₂⟩ := stabilizer_signs P hθ f M q hp hc p (stabilizer_point P _ k) h
  exact ⟨s,hs,tangent_scaled (P := P) _ p s h₁ μ.action,
    tangent_scaled (P := P) _ p s h₂ μ.action⟩

#print axioms fine_character
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
