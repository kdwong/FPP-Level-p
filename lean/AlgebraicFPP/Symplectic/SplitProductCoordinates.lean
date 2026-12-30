import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.ProductCoordinateBialgebra
import ClassicalFPP.ProductCoordinateTangent
import AlgebraicFPP.ProductPresentation
import ClassicalFPP.SectionFourZeroFactorCartan

/-! Composition of changes of coordinates and extension to a direct product. -/

noncomputable section
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen.Identifies
open SectionFour

theorem followed_by {A B C g h l : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} {Q : GKCoordinates B h} {R : GKCoordinates C l}
    {a : A ≃ₐc[ℂ] B} {b : B ≃ₐc[ℂ] C} {i : h ≃ₗ⁅ℂ⁆ g} {j : l ≃ₗ⁅ℂ⁆ h}
    (s : Identifies P Q a i) (t : Identifies Q R b j) :
    Identifies P R (a.trans b) (j.trans i) where
  tangent D := (congrArg i (t.tangent D)).trans ((s.tangent _).trans
    (congrArg P.inclusion (LieHom.congr_fun (coordinateTangentMap_comp a.toBialgHom b.toBialgHom) D).symm))
  adjoint p x := (congrArg i (t.adjoint p x)).trans (s.adjoint _ _)

section FactorMaps

variable {U V W X Y : Type}
  [CommRing U] [HopfAlgebra ℂ U] [CommRing V] [HopfAlgebra ℂ V]
  [CommRing W] [HopfAlgebra ℂ W] [CommRing X] [HopfAlgebra ℂ X]
  [CommRing Y] [HopfAlgebra ℂ Y]
  (z : U →ₐc[ℂ] W) (φ : X →ₐc[ℂ] Y)
  (i : U →ₐc[ℂ] X) (j : V →ₐc[ℂ] X) (i' : W →ₐc[ℂ] Y) (j' : V →ₐc[ℂ] Y)

private theorem tangent_factors
    (hi : ∀ x, φ (i x) = i' (z x)) (hj : ∀ y, φ (j y) = j' y)
    (D : AlgebraicGroupLieAlgebra ℂ Y) :
    coordinateTangentMap z (coordinateTangentMap i' D) =
        coordinateTangentMap i (coordinateTangentMap φ D) ∧
      coordinateTangentMap j' D = coordinateTangentMap j (coordinateTangentMap φ D) := by
  have hi' : φ.comp i = i'.comp z := DFunLike.ext _ _ hi
  have hj' : φ.comp j = j' := DFunLike.ext _ _ hj
  have hl := coordinateTangentMap_comp i φ
  have hr := coordinateTangentMap_comp j φ
  rw [hi', coordinateTangentMap_comp z i'] at hl
  rw [hj'] at hr
  exact ⟨LieHom.congr_fun hl D, LieHom.congr_fun hr D⟩

end FactorMaps

section ChangeFirst

variable (A B D : Type) [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℝ D]
  {𝔞 𝔟 𝔡 : Type} [LieRing 𝔞] [LieAlgebra ℂ 𝔞]
  [LieRing 𝔟] [LieAlgebra ℂ 𝔟] [LieRing 𝔡] [LieAlgebra ℂ 𝔡]
  (R : GKCoordinates (ℂ ⊗[ℝ] A) 𝔞) (F : GKCoordinates (ℂ ⊗[ℝ] B) 𝔟)
  (R' : GKCoordinates (ℂ ⊗[ℝ] D) 𝔡)
  (z : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] D)) (u : 𝔡 ≃ₗ⁅ℂ⁆ 𝔞)

local notation "X₁" => (ℂ ⊗[ℝ] (A ⊗[ℝ] B))
local notation "X₂" => (ℂ ⊗[ℝ] (D ⊗[ℝ] B))
local notation "u₁" => firstProductLieEquiv («T» := 𝔟) u
local notation "R₁" => productPairCoordinates R F
local notation "R₂" => productPairCoordinates R' F


local notation "φ" => productCoordinateCongrLeft A B z

theorem on_first (h : Identifies R R' z u) :
    Identifies (A := X₁) (B := X₂) (g := 𝔞 × 𝔟) (h := 𝔡 × 𝔟) (R₁) (R₂) (φ) (u₁) where
  tangent t := by
    have he := tangent_factors (U := ℂ ⊗[ℝ] A) (V := ℂ ⊗[ℝ] B)
      (W := ℂ ⊗[ℝ] D) (X := X₁) (Y := X₂) z.toBialgHom (φ).toBialgHom
      (productCoordinateInl A B) (productCoordinateInr A B)
      (productCoordinateInl D B) (productCoordinateInr D B)
      (DFunLike.congr_fun (productCoordinateCongrLeft_inl A B z))
      (DFunLike.congr_fun (productCoordinateCongrLeft_inr A B z)) t
    exact Prod.ext ((h.tangent (coordinateTangentMap (A := ℂ ⊗[ℝ] D) (B := X₂)
      (productCoordinateInl D B) t)).trans (congrArg R.inclusion he.1)) (congrArg F.inclusion he.2)
  adjoint p x := by
    have hl : (p.comp (φ).toBialgHom.toAlgHom).comp (productCoordinateInl A B).toAlgHom =
        (p.comp (productCoordinateInl D B).toAlgHom).comp z.toBialgHom.toAlgHom :=
      AlgHom.ext fun y ↦ congrArg p (DFunLike.congr_fun (productCoordinateCongrLeft_inl A B z) y)
    have hr : (p.comp (φ).toBialgHom.toAlgHom).comp (productCoordinateInr A B).toAlgHom =
        p.comp (productCoordinateInr D B).toAlgHom :=
      AlgHom.ext fun y ↦ congrArg p (DFunLike.congr_fun (productCoordinateCongrLeft_inr A B z) y)
    rw [ClassicalFPP.product_adjoint_atPoint R' F, ClassicalFPP.product_adjoint_atPoint R F, hl, hr]
    exact Prod.ext (h.adjoint (p.comp (productCoordinateInl D B).toAlgHom) x.1) rfl

end ChangeFirst
end ClassicalFPP.SectionTen.Identifies
