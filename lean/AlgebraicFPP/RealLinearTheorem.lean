import SharedGK.Modules.Basic
import AlgebraicFPP.LinearCoordinatesTheorem
import AlgebraicFPP.RealCompactCoordinates
import AlgebraicFPP.RealMatrixTorus
import AlgebraicFPP.CompactAdjointOrbit
import AlgebraicFPP.RealFirstLevel

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G' : Type} [CommRing G'] [HopfAlgebra ℝ G']
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G')]

open Matrix CategoryTheory SectionSix
open TypeBD
open Rows TypeC
open scoped Classical
open TypeBD.Matrices
variable {m N : ℕ} {odd : Bool}
variable {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A₁) l} (R : S.Presentation)
variable {W : Type} [AddCommGroup W] [Module ℂ W]
local notation "J₀" => Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)
local notation "s" => TypeBD.opposite (n := m+1) (odd := odd)

/-- A real special linear form with its column representation. The
connected torus is constructed from the full matrix coroots. The
orthogonal branching rule and the spectral assertions concern the
two components of the full orthogonal group. -/
theorem theorem11_real_linear (H' : ClassicalLinearRealGroup G')
    (e : AlgebraicGroupLieAlgebra ℝ G' ≃ₗ⁅ℝ⁆ 𝔤₀)
    (hn : 2 ≤ m+1 ∨ odd = true) (hN : N = 2*(m+1) + odd.toNat)
    {σ : RationalRepresentation A₁ W} (T : OrthogonalTypes R σ N) :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, ∀ h : H.HasCompactPair P,
    letI := P.complex_isKilling
    letI := HasCompactPair.finite_type (G := H) h
    let hP := HasCompactPair.adjoint_real (G := H) h
    ∀ (M : MatrixRealization 𝔤 (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1))),
    (∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
      -M.φ X (s j) (s i)) →
    (∀ X : P.k, M.φ (complexificationConjugation 𝔤₀ X.val) = -(M.φ X.val)ᴴ) →
    ∀ (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (J₀ → ℂ)),
    (letI := c
     ∀ D, (M.φ (P.inclusion D)).toLin' = lieAction (J₀ → ℂ) D) →
    GoodRangeSimple (P := P) (HasCompactPair.reductive (G := H) h) →
    ∀ (K : CompactRealization A) (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1),
    let ha := K.linearlyReductive
    let E₀ := ambientPresentation P ha
    (∀ {D : CompactWeightData P} (C : TypeBD.Matrices D (m+1) odd),
      C.phi = M.φ → D.HasKillingNorm →
      ∃ G₀ : OrthogonalData R ha C hP (by omega : m+1 ≤ N) σ T,
      ∀ {E : CompactWeightData P} (L : TypeBD.Matrices E (m+1) odd) (hE : E.HasKillingNorm)
        (F : OrthogonalData R ha L hP (by omega : m+1 ≤ N) σ T),
      F.cover = G₀.cover → F.conjugation = G₀.conjugation → C.Reindexes L →
      ∀ (X : HC.{0} (ambient P ha)) (hX : Simple X)
      (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ), HermitianOn (P := P) (E₀) X H →
      ∀ (η : L.fullCartan.DominantRealParameter),
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ¬ HasProperWeaklyGood ha X →
      ∀ (δ : CompactType A) (μ : Fin N → ℕ) (hm : Admissible N μ), column μ 1 ≤ m+1 →
      ∀ (hl : E.IsLowest (Representations.coaction (P := P.pairCoordinates)
        (R := E₀) X.obj) δ)
        (hδ : E.IsHighestWeight δ (weight L.q (planeRow hN μ)))
        (Z : HC.{0} R.pair)
        (f : Representation.IntertwiningMap (Z.obj.compactAction.comp F.cover.i)
          X.obj.compactAction),
        Simple Z → (∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (F.cover.p x) (f v)) →
        (Function.Bijective f ∨ Function.Bijective fun v ↦
          (f v,f (Z.obj.compactAction F.cover.cosets.r v))) →
        (T.label μ).Occurs (inCoordinates R Z).coaction →
        (∃ B : (inCoordinates R Z).InvariantHermitianForm F.conjugation, B.toForm.Nondegenerate) →
        SpectralTransfer R ha L hE hn hN K hP hk T X hm F Z f) →
    Theorem11 G' H' := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) h
  let hP := HasCompactPair.adjoint_real (G := H) h
  dsimp only
  intro M hθ hr c hd hi K hk
  letI := ambientPresentation P K.linearlyReductive
  intro hv
  obtain ⟨D,C,hD,hC⟩ := TypeBD.compact_weights P M hθ hr K.algebraicPoints hk
  obtain ⟨F,hv⟩ := hv C hC hD
  obtain ⟨U⟩ := real_matrix_torus (H := H) h C
  exact theorem11_of_linear_coordinates H' e P K hP hk M c hd D C.fullCartan hD
    (C.firstLevel_of_spectral_transfer R K.linearlyReductive hD hn hN K hP hk T U
      (HasCompactPair.orbits (G := H) h) hi F hv)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
