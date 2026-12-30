import AlgebraicFPP.Symplectic.ZuckermanSourceIso
import AlgebraicFPP.Symplectic.RelativeBlockCoordinates
import AlgebraicFPP.Symplectic.CoordinateRestriction

/-! Quotients of the principal series of the block Levi, in either system of coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour SectionTen RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

open Representations

section
variable (Q : C.BlockInductionCoordinates d B D)

/-- A quotient of normalized minimal-parabolic induction of the
specified character of the block Levi. -/
def PrincipalQuotient (X : Representations.{0} Q.leviPair) : Prop :=
  ∃ (Z : Representations.{0} Q.leviPair) (π : Z ⟶ X),
    Function.Surjective (linearMap π) ∧ Q.IsPrincipalSeries Z

theorem principal_series_of_iso {X Y : Representations.{0} Q.leviPair}
    (e : Y ≅ X) (h : Q.IsPrincipalSeries X) : Q.IsPrincipalSeries Y := by
  obtain ⟨W,M,d',hw,hm,hd⟩ := h
  exact ⟨W,M,d'.comp (linearMap e.hom),hw,hm,hd.of_source_iso e⟩

end

variable {A₀ B₀ g₀ l : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g₀] [LieAlgebra ℂ g₀]
  [LieRing l] [LieAlgebra ℂ l] {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation]
  {L : GKCoordinates B₀ l} [L.Presentation] {a : A₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)}
  {j : g ≃ₗ⁅ℂ⁆ g₀} {u : Identifies P₀ P a j} {N : RelativeNormalizedInductionData P₀ L}
  {Q : C.BlockInductionCoordinates d B D}


namespace RelativeCoordinates
variable (r : Q.RelativeCoordinates N u)

theorem lift_quotient (hB : AlgebraicPointsSeparate B)
    (W : Representations.{0} L) (h : Q.PrincipalQuotient (r.on_levi.pull hB W)) :
    ∃ (V : Representations.{0} L) (π : V ⟶ W),
      Function.Surjective (linearMap π) ∧ Q.IsPrincipalSeries (r.on_levi.pull hB V) := by
  obtain ⟨Z,π,hπ,hZ⟩ := h
  have hA := (inferInstance : L.Presentation).separates
  let V := r.on_levi.reverse.pull hA Z
  have hs (T : Representations.{0} L) (f : Z.V →ₗ[ℂ] T.V) :
      Z.Intertwines (r.on_levi.pull hB T) f ↔ V.Intertwines T f :=
    r.on_levi.reverse_restriction hB r.on_levi hA LieHom.id LieHom.id
      (fun _ ↦ rfl) Z T f
  have hπ' := (hs W _).mp (morphism_intertwines π)
  let e : Z ≅ r.on_levi.pull hB V :=
    isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ((hs V LinearMap.id).mpr (intertwines_id V))
  let f := linearMap π
  exact ⟨V,ofMap f hπ',hπ,Q.principal_series_of_iso e.symm hZ⟩

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
