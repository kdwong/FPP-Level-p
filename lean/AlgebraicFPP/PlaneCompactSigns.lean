import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpectralSupport
import AlgebraicFPP.PlaneWeightSeparation
import AlgebraicFPP.RealPlaneProductSign

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A compact operator normalizing the compact Cartan by the individual
determinants sends a joint weight vector into the corresponding weight line.
The condition on the product of the determinants is part of the definition
of a sign in the connected orthogonal group. -/
theorem reflected_mem
    (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ V)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (H : Fin n → End ℂ V)
    (he : ∀ u i, H i (e u) = frequency d u i • e u)
    (δ : Signs n) (T : End ℂ V)
    (hT : ∀ i v, T (H i v) = δ.val i • H i (T v))
    (s : PlaneSigns n) (a : Fin n → ℕ) :
    T (e (s,a)) ∈ Submodule.span ℂ
      (Set.range fun b ↦ e (changeOrientation δ s,b)) := by
  have hw (i) : H i (T (e (s,a))) =
      frequency d (changeOrientation δ s,a) i • T (e (s,a)) := by
    have eq := congrArg (fun v : V ↦ δ.val i • v) (hT i (e (s,a)))
    rw [he,map_smul,smul_smul,smul_smul,δ.property.1 i,one_smul] at eq
    rw [← eq]
    simp only [frequency, changeOrientation, mul_assoc]
  apply mem_of_support e
  intro u hu
  have hi := frequency_injective hd (support_weight e H (frequency d) he hw hu)
  exact ⟨a,congrArg e hi.symm⟩

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
