import SharedGK.Modules.Basic
import ClassicalFPP.SectionTenIdentifiedAction

/-! Evaluation of the determinant twist of a tensor product. -/
noncomputable section
open scoped TensorProduct
namespace ClassicalFPP.SectionTen
open RationalComodule

variable {A B C V W : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- When the first action is multiplied by a scalar and the second
action is unchanged, the tensor product is multiplied by the same scalar.
The compact coactions may be given in different coordinates. -/
theorem factored_point
    (p : C →ₐ[ℂ] ℂ) (k : A →ₐ[ℂ] ℂ) (t : B →ₐ[ℂ] ℂ)
    (c d d' b e : TauCeti.Comodule ℂ C (V ⊗[ℂ] W))
    (v : V) (w : W) (u u' x : TauCeti.Comodule ℂ A V) (y y' : TauCeti.Comodule ℂ B W)
    (s r : ℂ)
    (hc : atPoint p c (v ⊗ₜ[ℂ] w) = atPoint p d (v ⊗ₜ[ℂ] w))
    (hd : d = d')
    (h₁ : atPoint p d' (v ⊗ₜ[ℂ] w) = atPoint k u v ⊗ₜ[ℂ] atPoint t y w)
    (hb : atPoint p b (v ⊗ₜ[ℂ] w) = atPoint p e (v ⊗ₜ[ℂ] w))
    (h₂ : atPoint p e (v ⊗ₜ[ℂ] w) = atPoint k x v ⊗ₜ[ℂ] atPoint t y' w)
    (hu : u = u') (hy : y = y') (hs : s = r)
    (hk : atPoint k u' v = r • atPoint k x v) :
    atPoint p c (v ⊗ₜ[ℂ] w) = s • atPoint p b (v ⊗ₜ[ℂ] w) := by
  rw [hc,hd,h₁,hb,h₂,hu,hy,hs,hk,TensorProduct.smul_tmul']

end ClassicalFPP.SectionTen
