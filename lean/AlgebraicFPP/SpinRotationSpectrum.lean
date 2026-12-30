import SharedGK.Modules.Basic
import AlgebraicFPP.SpinPlaneSquare
import AlgebraicFPP.SpinAngularWeights

/-! Eigenvalues of the generator of a simultaneous rotation. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes
open CliffordAlgebra SpinClifford
variable {n c : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
set_option quotPrecheck false
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}

theorem rowGenerator_angular
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
    (z : ℂ) {i j : Fin n} (h : i ≠ j) :
    EigenSpanning (Complex.I • rowGenerator F z i j) HalfAngular := by
  refine EigenSpanning.half ?_ ⟨1,by norm_num,by norm_num⟩ ⟨-1,by norm_num,by norm_num⟩
  intro x
  have he : rowGenerator F z i j (rowGenerator F z i j x) = -(1/4 : ℂ) • x :=
    LinearMap.congr_fun (rowGenerator_square F z h) x
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,he,smul_smul,Complex.I_mul_I,
    neg_one_smul,neg_smul,neg_neg]

theorem definingGenerator_angular {i j : Fin c} (h : i ≠ j) :
    EigenSpanning (Complex.I • definingGenerator i j) VectorAngular := by
  refine EigenSpanning.vector ?_ ⟨0,by norm_num,by simp⟩ ⟨1,by norm_num,by simp⟩
    ⟨-1,by norm_num,by simp⟩
  let T := definingGenerator i j
  have hi (v) : T v i = v j := by
    simp [T,definingGenerator_apply,Pi.basisFun_apply,h,h.symm]
  have hj (v) : T v j = -v i := by
    simp [T,definingGenerator_apply,Pi.basisFun_apply,h,h.symm]
  have he (v) : T (T (T v)) = -(T v) := by
    change T (T v) j • Pi.basisFun ℂ _ i - T (T v) i • Pi.basisFun ℂ _ j =
      -(v j • Pi.basisFun ℂ _ i - v i • Pi.basisFun ℂ _ j)
    rw [hj,hi,hi,hj,neg_smul,neg_smul]
    abel
  intro x
  change Complex.I • T (Complex.I • T (Complex.I • T x)) = Complex.I • T x
  rw [map_smul,map_smul,map_smul,he,smul_smul,Complex.I_mul_I,neg_one_smul,smul_neg,neg_neg]

def simultaneousGenerator (S : SpinPlanes n c → End ℂ V) (p : Pl n) (q : Pl c) : End ℂ V :=
  Complex.I • (S (.inl p) + S (.inr q))

theorem spinGenerator_angular
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
    (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W) (z w : ℂ)
    (p : Pl n) (q : Pl c) :
    EigenSpanning (simultaneousGenerator (spinPairGenerator F G z w) p q) SpinAngular := by
  refine (rowGenerator_angular F z p.property).tensor (rowGenerator_angular G w q.property)
    ?_ (fun x y hx hy ↦ ⟨x,y,hx,hy,rfl⟩)
  intro x y
  simp only [simultaneousGenerator,spinPairGenerator,LinearMap.smul_apply,LinearMap.add_apply,
    pairGenerator_tmul,firstGenerator,secondGenerator,LinearMap.zero_apply,TensorProduct.tmul_zero,
    TensorProduct.zero_tmul,add_zero,zero_add,smul_add,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

theorem vectorGenerator_angular (p : Pl n) (q : Pl c) :
    EigenSpanning (simultaneousGenerator (secondGenerator definingGenerator) p q) VectorAngular := by
  simp only [simultaneousGenerator,secondGenerator,zero_add]
  exact definingGenerator_angular q.property

end ClassicalFPP.SectionSeven.Axes
