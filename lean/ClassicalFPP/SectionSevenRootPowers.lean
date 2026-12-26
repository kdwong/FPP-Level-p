import ClassicalFPP.SectionSevenVermaCharacter

/-! Simple root powers on a weight vector in the defining
representation. Only bounds on coroot eigenvalues are needed. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "P" => positiveRootSubalgebra C.h C.positiveElement
local notation "B" => nonnegativeRootSubalgebra C.h C.positiveElement
local notation "N" => positiveRootSubalgebra C.h (-C.positiveElement)


variable {E : Type} [AddCommGroup E] [Module ℂ E] [LieRingModule g E] [LieModule ℂ g E]

/-- The relations imposed on the image of a lowest coefficient. -/
def RaisingRelations (χ : Module.Dual ℂ C.h) (u : E) : Prop :=
  ∀ α : C.h.root, 0 < (α.1 C.positiveElement).re →
    ∀ m : ℕ, χ (IsKilling.coroot α.1) = (m : ℂ) →
      ∀ X ∈ rootSpace C.h (α.1 : C.h → ℂ), (LieModule.toEnd ℂ g E X ^ (m+1)) u = 0

def oppositeCartan : PositiveCartan g where
  h := C.h
  positiveElement := -C.positiveElement
  regular a := by simpa only [map_neg, Complex.neg_re, neg_ne_zero] using C.regular a

theorem RaisingRelations.opposite {χ : Module.Dual ℂ C.h} {u : E}
    (t : RaisingRelations C χ u) (α : C.h.root) (ha : 0 < (α.1 (-C.positiveElement)).re)
    (m : ℕ) (hm : (-χ) (IsKilling.coroot α.1) = (m : ℂ)) (X : g)
    (hX : X ∈ rootSpace C.h (-(α.1 : C.h → ℂ))) :
    (LieModule.toEnd ℂ g E X ^ (m+1)) u = 0 := by
  let β := C.rootSystem.reflectionPerm α α
  have he : C.rootSystem.root β = -C.rootSystem.root α := C.rootSystem.root_eq_neg_iff.mpr rfl
  have hc : C.rootSystem.coroot β = -C.rootSystem.coroot α :=
    C.rootSystem.coroot_eq_neg_iff.mpr rfl
  have hβ : 0 < (β.1 C.positiveElement).re := by
    change 0 < (C.rootSystem.root β C.positiveElement).re
    rw [he, LinearMap.neg_apply, ← map_neg]
    exact ha
  apply t β hβ m _ X
  · have hh : (β.1 : C.h → ℂ) = -(α.1 : C.h → ℂ) := congrArg DFunLike.coe he
    rwa [hh]
  change χ (C.rootSystem.coroot β) = _
  rw [hc, map_neg]
  exact hm

theorem string_eigenvalue {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {W : Type} [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    {H X : L} {w : W} {t : ℂ} (hr : ⁅H,X⁆ = (2 : ℂ) • X) (hw : ⁅H,w⁆ = t • w) (k : ℕ) :
    ⁅H, (LieModule.toEnd ℂ L W X ^ k) w⁆ =
      (t + 2 * (k : ℂ)) • (LieModule.toEnd ℂ L W X ^ k) w := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply, leibniz_lie, hr,
      smul_lie, ih, lie_smul, ← add_smul, Nat.cast_succ]
    congr 1
    ring

/-- If the shifted weight is dominant, a nonzero (m+1)-st power
would have eigenvalue at least m+2. In an orthogonal vector
representation the maximum is one on a long root and two on a
short root. The compact half-integral weight has m ≥ 1 in the latter case. -/
theorem raising_of_bounds {χ ν : Module.Dual ℂ C.h} {u : E}
    (hw : ∀ Y : C.h, ⁅(Y : g), u⁆ = ν Y • u)
    (bounds : ∀ α : C.h.root, 0 < (α.1 C.positiveElement).re →
      0 ≤ ((χ + ν) (IsKilling.coroot α.1)).re ∧
      ∀ (t : ℂ) (w : E), w ≠ 0 → ⁅(IsKilling.coroot α.1 : g), w⁆ = t • w →
        t.re < (χ (IsKilling.coroot α.1)).re + 2) :
    RaisingRelations C χ u := by
  intro α ha m hm X hX
  have hr : ⁅(IsKilling.coroot α.1 : g), X⁆ = (2 : ℂ) • X := by
    have hh := IsKilling.lie_eq_smul_of_mem_rootSpace hX (IsKilling.coroot α.1)
    change ⁅(IsKilling.coroot α.1 : g), X⁆ = α.1 (IsKilling.coroot α.1) • X at hh
    rw [show α.1 (IsKilling.coroot α.1) = 2 from C.rootSystem.coroot_root_two α] at hh
    exact hh
  obtain ⟨hpos, hb⟩ := bounds α ha
  by_contra hn
  have h := hb _ _ hn (string_eigenvalue hr (hw _) (m+1))
  norm_num [hm, Complex.mul_re] at hpos h
  linarith

end ClassicalFPP.SectionSeven
