import AlgebraicFPP.TwoRowContraction

/-! A tensor intertwiner reconstructed from its dual coefficients. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace BilinearCoefficient
open HighestGrade SectionFive

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
local notation "L" => (U ⊗[ℂ] V) ⊗[ℂ] W
variable {T S : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup S] [Module ℂ S]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  (G : S →ₗ[ℂ] Module.Dual ℂ V →ₗ[ℂ] T →ₗ[ℂ] Module.Dual ℂ U →ₗ[ℂ] W)

private def value (t : T) (s : S) :
    Module.Dual ℂ U →ₗ[ℂ] Module.Dual ℂ V →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun f l ↦ G s l t f)
    (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
    (fun _ _ _ ↦ by rw [map_add]; rfl) (fun _ _ _ ↦ by rw [map_smul]; rfl)

private def pairMap : T →ₗ[ℂ] S →ₗ[ℂ] (L) :=
  LinearMap.mk₂ ℂ (fun t s ↦ dualTensor (value G t s))
    (by
      intro x y s
      apply contract_ext
      intro f l
      rw [map_add,contract_dualTensor,contract_dualTensor,contract_dualTensor]
      exact LinearMap.congr_fun (map_add (G s l) x y) f)
    (by
      intro c t s
      apply contract_ext
      intro f l
      rw [map_smul,contract_dualTensor,contract_dualTensor]
      exact LinearMap.congr_fun (map_smul (G s l) c t) f)
    (by
      intro t x y
      apply contract_ext
      intro f l
      rw [map_add,contract_dualTensor,contract_dualTensor,contract_dualTensor]
      change G (x+y) l t f = _
      rw [map_add]
      rfl)
    (by
      intro c t s
      apply contract_ext
      intro f l
      rw [map_smul,contract_dualTensor,contract_dualTensor]
      change G (c • s) l t f = _
      rw [map_smul]
      rfl)

/-- Tensor map reconstructed from the four linear variables. -/
def realize : T ⊗[ℂ] S →ₗ[ℂ] (L) :=
  TensorProduct.lift (pairMap G)

@[simp] theorem contract_realize
    (t : T) (s : S) (f : Module.Dual ℂ U) (l : Module.Dual ℂ V) :
    contract (product f l) (realize G (t ⊗ₜ[ℂ] s)) = G s l t f :=
  contract_dualTensor (value G t s) f l

theorem realize_left (A : Module.End ℂ T) (B : Module.End ℂ U) (D : Module.End ℂ W)
    (h : ∀ r l y f, G r l (A y) f = D (G r l y f) + G r l y (f.comp B))
    (z : T ⊗[ℂ] S) :
    realize G (A.rTensor S z) = tensorAction (B.rTensor V) D (realize G z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul t s =>
    apply contract_ext
    intro f l
    have he : (product f l).comp (B.rTensor V) = product (f.comp B) l := by
      apply TensorProduct.ext'
      intro u v
      rfl
    rw [LinearMap.rTensor_tmul,contract_action,he,contract_realize,contract_realize,contract_realize]
    exact h s l t f

theorem realize_right (A : Module.End ℂ S) (B : Module.End ℂ V) (D : Module.End ℂ W)
    (h : ∀ r l y f, G (A r) l y f = D (G r l y f) + G r (l.comp B) y f)
    (z : T ⊗[ℂ] S) :
    realize G (A.lTensor T z) = tensorAction (B.lTensor U) D (realize G z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul t s =>
    apply contract_ext
    intro f l
    have he : (product f l).comp (B.lTensor U) = product f (l.comp B) := by
      apply TensorProduct.ext'
      intro u v
      rfl
    rw [LinearMap.lTensor_tmul,contract_action,he,contract_realize,contract_realize,contract_realize]
    exact h s l t f

end BilinearCoefficient

end ClassicalFPP
