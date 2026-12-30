import AlgebraicFPP.Symplectic.BlockPrincipalQuotient

/-! Subquotients of the principal series on the fine Levi before and after a change of coordinates. -/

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

variable {A₀ B₀ g₀ l : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g₀] [LieAlgebra ℂ g₀]
  [LieRing l] [LieAlgebra ℂ l] {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation]
  {L : GKCoordinates B₀ l} [L.Presentation] {a : A₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)}
  {j : g ≃ₗ⁅ℂ⁆ g₀} {u : Identifies P₀ P a j} {N : RelativeNormalizedInductionData P₀ L}
  {Q : C.BlockInductionCoordinates d B D}


namespace RelativeCoordinates
variable (r : Q.RelativeCoordinates N u)

theorem lift_principal_subquotient (hB : AlgebraicPointsSeparate B)
    (W : Representations.{0} L) (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z)
    (hs : Representations.IsSubquotient (r.on_levi.pull hB W) Z) :
    ∃ V : Representations.{0} L, Representations.IsSubquotient W V ∧
      Q.IsPrincipalSeries (r.on_levi.pull hB V) := by
  obtain ⟨U,i,q,hi,hq⟩ := hs
  have hA := (inferInstance : L.Presentation).separates
  let V := r.on_levi.reverse.pull hA Z
  let S := r.on_levi.reverse.pull hA U
  have ht (Y : Representations.{0} Q.leviPair) (T : Representations.{0} L)
      (f : Y.V →ₗ[ℂ] T.V) :
      Y.Intertwines (r.on_levi.pull hB T) f ↔ (r.on_levi.reverse.pull hA Y).Intertwines T f :=
    r.on_levi.reverse_restriction hB r.on_levi hA LieHom.id LieHom.id
      (fun _ ↦ rfl) Y T f
  let e : Z ≅ r.on_levi.pull hB V :=
    isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V)
      ((ht Z V LinearMap.id).mpr (intertwines_id V))
  have he := (ht U V _).mp (morphism_intertwines (i ≫ e.hom))
  have hf := (ht U W _).mp (morphism_intertwines q)
  exact ⟨V,⟨S,ofMap _ he,ofMap _ hf,hi,hq⟩,Q.principal_series_of_iso e.symm hZ⟩

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
