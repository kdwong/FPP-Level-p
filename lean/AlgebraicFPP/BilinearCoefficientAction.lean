import ClassicalFPP.SectionFourMatrixTensorOccurrence

/-! Actions of a commuting Lie algebra on bilinear coefficients. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace BilinearCoefficient
attribute [local instance 100] LieRing.ofAssociativeRing

variable (T U : Type) [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
  {W g : Type} [AddCommGroup W] [Module ℂ W] [LieRing g] [LieAlgebra ℂ g]
local notation "L" => T →ₗ[ℂ] U →ₗ[ℂ] W

/-- Postcomposition in a bilinear coefficient. -/
def post (B : Module.End ℂ W) : Module.End ℂ (L) where
  toFun F := { toFun := fun t ↦ B.comp (F t)
               map_add' := by intro x y; rw [map_add,LinearMap.comp_add]
               map_smul' := by intro r x; rw [map_smul]; ext u; exact map_smul B r (F x u) }
  map_add' F G := by ext t u; exact map_add B (F t u) (G t u)
  map_smul' c F := by ext t u; exact map_smul B c (F t u)

@[simp] theorem post_apply (B : Module.End ℂ W) (F : L) (t : T) (u : U) :
    post T U B F t u = B (F t u) := rfl

/-- Action through the values of the coefficient. -/
def action (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ W) : g →ₗ⁅ℂ⁆ Module.End ℂ (L) where
  toFun x := post T U (ρ x)
  map_add' x y := by rw [map_add]; ext; rfl
  map_smul' a x := by rw [map_smul]; ext; rfl
  map_lie' := by
    intro x y
    rw [ρ.map_lie]
    ext F t u
    rfl

@[simp] theorem action_apply (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (x : g) (F : L) (t : T) (u : U) :
    action T U ρ x F t u = ρ x (F t u) := rfl

theorem power_apply (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (x : g) (n : ℕ) (F : L) (t : T) (u : U) :
    (action T U ρ x ^ n) F t u = (ρ x ^ n) (F t u) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,action_apply,ih]

variable {T U}

/-- Vanishing is precisely the infinitesimal covariance relation
of a coefficient of a map from $T$ into $U^*\otimes W$. -/
def defect (a : Module.End ℂ T) (b : Module.End ℂ W) (c : Module.End ℂ U) :
    Module.End ℂ (L) where
  toFun F := F.comp a - (post T U b F + F.compl₂ c)
  map_add' F G := by
    ext t u
    change F (a t) u + G (a t) u - (b (F t u + G t u) + (F t (c u) + G t (c u))) =
      F (a t) u - (b (F t u) + F t (c u)) + (G (a t) u - (b (G t u) + G t (c u)))
    rw [map_add]
    abel
  map_smul' z F := by
    ext t u
    change z • F (a t) u - (b (z • F t u) + z • F t (c u)) =
      z • (F (a t) u - (b (F t u) + F t (c u)))
    rw [map_smul,smul_sub,smul_add]

theorem defect_apply (a : Module.End ℂ T) (b : Module.End ℂ W) (c : Module.End ℂ U)
    (F : L) (t : T) (u : U) :
    defect a b c F t u = F (a t) u - (b (F t u) + F t (c u)) := rfl

theorem defect_commutes (a : Module.End ℂ T) (b : Module.End ℂ W) (c : Module.End ℂ U)
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (h : ∀ x y, b (ρ x y) = ρ x (b y))
    (x : g) (F : L) :
    defect a b c (action T U ρ x F) = action T U ρ x (defect a b c F) := by
  ext t u
  simp only [defect_apply,action_apply,h,map_add,map_sub]

end BilinearCoefficient

end ClassicalFPP
