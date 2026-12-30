import AlgebraicFPP.OrthogonalRefinement

/-! A refinement of the first summand identifies its centralizer with
a prescribed Lie subalgebra and leaves the other summand unchanged. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g


variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'}
local notation "L₁" => block φ s Q.grading.val
local notation "L₂" => block φ sᶜ Q.grading.val
local notation "L₃" => block φ s Q'.grading.val
local notation "L₄" => block φ sᶜ Q'.grading.val

namespace OrthogonalRefinement

variable (D : OrthogonalRefinement Q Q' φ s)
  {l : Type} [LieRing l] [LieAlgebra ℂ l]
  (e : (block φ s Q.grading.val) ≃ₗ⁅ℂ⁆ l) (S : LieSubalgebra ℂ l)
  (h : ∀ (x : block φ s Q.grading.val) (y : block φ sᶜ Q.grading.val),
    x.val + y.val ∈ Q'.l ↔ e x ∈ S)
local notation "i₃" => LieSubalgebra.inclusion D.left

include h in
theorem in_refined_levi (x : L₁) :
    x.val ∈ (L₃) ↔ e x ∈ S := by
  have he := h x 0
  rw [show (0 : L₂).val = (0 : 𝔤) by rfl,add_zero,OrthogonalCut.mem_levi] at he
  exact ⟨fun hx ↦ he.mp hx.2,fun hx ↦ ⟨x.property.1,he.mpr hx⟩⟩

def firstLevi : (L₃) ≃ₗ⁅ℂ⁆ S := by
  let f := e.toLieHom.comp (i₃)
  have he (x : L₁) : x.val ∈ (L₃) ↔ e x ∈ S :=
    in_refined_levi e S h x
  let m : (L₃) →ₗ⁅ℂ⁆ S :=
    { toFun x := ⟨f x,(he ((i₃) x)).mp x.property⟩
      map_add' x y := Subtype.ext (map_add f x y)
      map_smul' c x := Subtype.ext (map_smul f c x)
      map_lie' {x y} := Subtype.ext (f.map_lie x y) }
  apply LieEquiv.ofBijective m
  constructor
  · intro x y hxy
    have h : (i₃) x = (i₃) y := e.injective (congrArg Subtype.val hxy)
    have he := congrArg Subtype.val h
    exact Subtype.ext he
  intro y
  let x := e.symm y.val
  have hx : e x = y.val := e.apply_symm_apply _
  have hm : x.val ∈ (L₃) := (he x).mpr (hx.symm ▸ y.property)
  refine ⟨⟨x.val,hm⟩,Subtype.ext ?_⟩
  exact hx

theorem firstLevi_apply (x : L₃) :
    (D.firstLevi e S h x).val = e ((i₃) x) := rfl

def product (L : (L₃) ≃ₗ⁅ℂ⁆ S) : (S × (L₄)) ≃ₗ⁅ℂ⁆ Q'.l :=
  let O := D.cut
  LieEquiv.ofBijective
    (join φ s Q'.grading.val Q'.l (OrthogonalCut.mem_levi Q') L.symm)
    (join_bijective φ s Q'.grading.val Q'.l (OrthogonalCut.mem_levi Q') L.symm
      O.involutive O.opposite O.eigenvalue O.diagonal O.separate)

theorem product_apply (L : (L₃) ≃ₗ⁅ℂ⁆ S) (x : S) (y : L₄) :
    ((D.product S L) (x,y)).val = (L.symm x).val + y.val := rfl

end OrthogonalRefinement

end ClassicalFPP.CompactFactor
