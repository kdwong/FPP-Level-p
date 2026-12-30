import AlgebraicFPP.GeneratedSkew
import AlgebraicFPP.GeneratedAdjoint

/-! Algebraic closure of the graph of the compact action on the defining
space of an orthogonal Lie algebra. -/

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

open TauCeti.Comodule Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (B)
variable (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

variable {J V : Type} [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (b : Basis J ℂ V) (M : Matrix J J ℂ)

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) g) (a : (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) → g)
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra M)

include hp in
/-- The graph on tangent vectors is unchanged on passing to the real
algebraic closure. The two tensors used here are the orthogonal form
and the action of the ambient Lie algebra on its defining space. -/
theorem tangent_orthogonal_graph
    (ha : letI := c; ∀ D : 𝔨, ∀ x : g, lieAction g D x = ⁅a D, x⁆)
    (hd : letI := d; ∀ D ∈ S, LinearMap.toMatrix b b (lieAction V D) = (φ (a D)).val)
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate S)) :
    letI := d
    let T := coordinateTangentMap (restrict S) E
    LinearMap.toMatrix b b (lieAction V T) = (φ (a T)).val := by
  letI := d
  let T := coordinateTangentMap (restrict S) E
  let L := skewAdjointMatricesLieSubalgebra M
  let f : g →ₗ⁅ℂ⁆ Module.End ℂ V :=
    (Matrix.toLinAlgEquiv b).toLieEquiv.toLieHom.comp (L.incl.comp φ.toLieHom)
  have hf : Function.Injective f := by
    intro x y h
    exact φ.injective (Subtype.ext ((Matrix.toLinAlgEquiv b).injective h))
  have hF (D : 𝔨) (hD : D ∈ S) : lieAction V D = f (a D) := by
    change lieAction V D = Matrix.toLin b b (φ (a D)).val
    rw [← hd D hD,Matrix.toLin_toMatrix]
  have hm : LinearMap.toMatrix b b (lieAction V T) ∈ L :=
    tangent_skew hp S d b M (fun D hD ↦ by rw [hd D hD]; exact (φ (a D)).property) E
  let Y : L := ⟨_,hm⟩
  have he : lieAction V T = f (φ.symm Y) := by
    change lieAction V T = Matrix.toLin b b (φ (φ.symm Y)).val
    rw [φ.apply_symm_apply]
    exact (Matrix.toLin_toMatrix b b _).symm
  have hy := tangent_adjoint hp S c d a f hf ha hF E (φ.symm Y) he
  exact congrArg Subtype.val ((φ.apply_symm_apply Y).symm.trans (congrArg φ hy))

end ClassicalFPP.CompactFactor
