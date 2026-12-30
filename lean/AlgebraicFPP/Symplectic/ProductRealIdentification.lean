import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.LeviProductCoordinates
import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.SectionFourSemilinearProduct
import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.SectionFourProductRealConjugation
import ClassicalFPP.CoordinateConjugationTransport
import SharedGK.RationalRepresentations.Points

/-! Real structures on a product of pairs from their compatibility on points
and on the Lie algebra. -/

noncomputable section

open Langlands.HarishChandra Langlands.RealCoveringGroups
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 230000
set_option diagnostics true
set_option maxRecDepth 3400
set_option Elab.async false

namespace ClassicalFPP.SectionThree

open SectionFour

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]

theorem coordinatePoint_transport {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    (φ : B ≃ₐc[ℂ] C) (γ : CoordinateConjugation B)
    (k : WithConv (C →ₐ[ℂ] ℂ)) :
    γ.point (pointPullback (k := ℂ) (C := B) (D := C) (F := ℂ) φ.toBialgHom k) =
      pointPullback (k := ℂ) (C := B) (D := C) (F := ℂ) φ.toBialgHom
        ((CoordinateConjugation.transport φ γ).point k) :=
  coordinatePoint_pull_conjugation (C := B) (D := C) φ.toBialgHom γ
    (CoordinateConjugation.transport φ γ)
    (fun x ↦ CoordinateConjugation.transport_intertwines (B := B) (C := C) φ γ x) k

private def identifiedRealStructure
    {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
    (Q : GKCoordinates C h) [Q.Presentation]
    (Γ : PairConjugation P) (φ : B ≃ₐc[ℂ] C) (j : h ≃ₗ⁅ℂ⁆ g)
    (e : SectionTen.Identifies P Q φ j)
    (κ : h ≃ₛₗ[starRingEnd ℂ] h) (hl : ∀ z, j (κ z) = Γ.lie (j z)) :
    PairConjugation Q :=
  pairCoordinateConjugation P Q φ.toBialgHom j.toLieHom j.injective Γ
    (CoordinateConjugation.transport φ Γ.coordinate) κ hl
    (CoordinateConjugation.transport_intertwines φ Γ.coordinate) e.tangent e.adjoint

local notation "B₃" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "W₃" => productPairCoordinates (A₁ := A₁) (A₂ := A₂) P₁ P₂
local notation "π₃" => productPointEquiv A₁ A₂

def LeviProductCoordinates.of_identification
    (Γ : PairConjugation P) (γ₁ : PairConjugation P₁) (γ₂ : PairConjugation P₂)
    (φ : B ≃ₐc[ℂ] B₃) (j : (g₁ × g₂) ≃ₗ⁅ℂ⁆ g)
    (h : SectionTen.Identifies (A := B) (B := B₃) P (W₃) φ j)
    (hl : ∀ z, j (semilinearProdCongr γ₁.lie γ₂.lie z) = Γ.lie (j z))
    (hc : ∀ p q, (CoordinateConjugation.transport (B := B) (C := B₃) φ Γ.coordinate).point ((π₃).symm (p,q)) =
      (π₃).symm (γ₁.coordinate.point p, γ₂.coordinate.point q)) :
    LeviProductCoordinates Γ γ₁ γ₂ := by
  let γ : CoordinateConjugation B₃ := CoordinateConjugation.transport (B := B) (C := B₃) φ Γ.coordinate
  let κ : (g₁ × g₂) ≃ₛₗ[starRingEnd ℂ] (g₁ × g₂) := semilinearProdCongr γ₁.lie γ₂.lie
  have hφ : ∀ z, φ (Γ.coordinate.equiv z) = γ.equiv (φ z) :=
    CoordinateConjugation.transport_intertwines (B := B) (C := B₃) φ Γ.coordinate
  let Γ₃ :=
    identifiedRealStructure (B := B) (C := B₃) (W₃) Γ φ j h κ hl
  have hp : ProductConjugationCompatibility (A₁ := A₁) (A₂ := A₂)
      (Q₁ := P₁) (Q₂ := P₂) γ₁ γ₂ Γ₃ := ⟨hc, fun _ _ ↦ rfl⟩
  exact ⟨φ, j, Γ₃, hl, hφ, hp, h.tangent, h.adjoint⟩

end ClassicalFPP.SectionThree
