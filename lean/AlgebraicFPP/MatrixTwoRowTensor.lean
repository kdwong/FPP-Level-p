import AlgebraicFPP.MatrixTwoRowCoefficient
import AlgebraicFPP.TwoRowReconstruction

/-! The two-row tensor rule with fixed contraction. -/
noncomputable section
open Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace BilinearCoefficient
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m n : ℕ}
  {U V T S W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
local notation "M" => Matrix (Fin (m+1)) (Fin (m+1)) ℂ
local notation "N" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ
local notation "L" => T →ₗ[ℂ] Module.Dual ℂ U →ₗ[ℂ] W

/-- A simultaneous two-row tensor map with prescribed contraction
against a weight functional for each of the two rows. -/
theorem two_rows_tensor
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ U) (ρ' : N →ₗ⁅ℂ⁆ Module.End ℂ V)
    (τ : M →ₗ⁅ℂ⁆ Module.End ℂ T) (τ' : N →ₗ⁅ℂ⁆ Module.End ℂ S)
    (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W) (σ' : N →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hc : ∀ X Y, Commute (σ X) (σ' Y))
    {a c : Fin (m+1) → ℤ} {b d : Fin (n+1) → ℤ}
    (ha : Antitone a) (hb : Antitone b) (hc' : Antitone c) (hd : Antitone d)
    (hu : MatrixActionIrreducible ρ) (hv : MatrixActionIrreducible ρ')
    (ht : MatrixActionIrreducible τ) (hs : MatrixActionIrreducible τ')
    (hU : MatrixActionHasHighestWeight ρ a) (hV : MatrixActionHasHighestWeight ρ' b)
    (hT : MatrixActionHasHighestWeight τ c) (hS : MatrixActionHasHighestWeight τ' d)
    {w : W} (hw : MatrixWeightRootConditions σ a c w)
    (hw' : MatrixWeightRootConditions σ' b d w) :
    ∃ (x : U ⊗[ℂ] V) (y : T ⊗[ℂ] S) (l : Module.Dual ℂ (U ⊗[ℂ] V))
      (F : T ⊗[ℂ] S →ₗ[ℂ] (U ⊗[ℂ] V) ⊗[ℂ] W),
      l x = 1 ∧ HighestGrade.contract l (F y) = w ∧
      (∀ (i : Fin (m+1) → ℂ) (j : Fin (n+1) → ℂ) z,
        l (tensorAction (ρ (diagonal i)) (ρ' (diagonal j)) z) =
          ((∑ k, (a k : ℂ) * i k) + ∑ k, (b k : ℂ) * j k) * l z) ∧
      ∀ X Y z, F (tensorAction (τ X) (τ' Y) z) =
        tensorAction (tensorAction (ρ X) (ρ' Y)) (σ X + σ' Y) (F z) := by
  obtain ⟨u,v,t,s,φ,ψ,G,hφ,hψ,hG,h₁,h₂,h₃,h₄⟩ :=
    two_rows ρ ρ' τ τ' σ σ' hc ha hb hc' hd hu hv ht hs hU hV hT hS hw hw'
  refine ⟨u ⊗ₜ[ℂ] v,t ⊗ₜ[ℂ] s,product φ ψ,realize G,?_,?_,?_,?_⟩
  · rw [product_tmul,hφ,hψ,one_mul]
  · rw [contract_realize,hG]
  · intro i j z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add]
    | tmul x y =>
      rw [tensorAction_tmul,map_add,product_tmul,product_tmul,product_tmul,h₁,h₂]
      ring
  intro X Y z
  have he : tensorAction (tensorAction (ρ X) (ρ' Y)) (σ X + σ' Y) =
      tensorAction ((ρ X).rTensor V) (σ X) + tensorAction ((ρ' Y).lTensor U) (σ' Y) := by
    apply TensorProduct.ext'
    intro f e
    simp only [tensorAction_tmul,LinearMap.add_apply,TensorProduct.tmul_add]
    change (((ρ X).rTensor V f + (ρ' Y).lTensor U f) ⊗ₜ[ℂ] e) + _ = _
    rw [TensorProduct.add_tmul]
    abel
  rw [he,LinearMap.add_apply]
  change realize G ((τ X).rTensor S z + (τ' Y).lTensor T z) = _
  rw [map_add,realize_left G _ _ _ (h₃ X),realize_right G _ _ _ (h₄ Y)]

end BilinearCoefficient

end ClassicalFPP
