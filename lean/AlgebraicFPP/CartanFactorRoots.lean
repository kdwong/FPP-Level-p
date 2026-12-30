import SharedGK.Modules.Basic
import ClassicalFPP.ParabolicLeviPositiveProjection

/-! The Cartan subalgebra on a direct factor of a Levi algebra.
The positive elements of the two Cartan subalgebras may differ. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {L S : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  {C : PositiveCartan L} {e : (L × S) ≃ₗ⁅ℂ⁆ Q.l}

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "𝔤" => ℂ ⊗[ℝ] g

/-- The inclusion and projection of a product of Lie algebras
restricted to the chosen Cartan subalgebras. -/
structure CartanFactor (Q : ProperThetaStableParabolic P B)
    (C : PositiveCartan L) (e : (L × S) ≃ₗ⁅ℂ⁆ Q.l) where
  inclusion : C.h →ₗ⁅ℂ⁆ Q.C.h
  projection : Q.C.h →ₗ⁅ℂ⁆ C.h
  include_eq : ∀ H, LieSubalgebra.inclusion Q.cartan_le_levi (inclusion H) = e (H.val,0)
  project_eq : ∀ H, (projection H).val =
    (e.symm (LieSubalgebra.inclusion Q.cartan_le_levi H)).1

namespace CartanFactor

variable (F : CartanFactor Q C e)
local notation "H₀" => F.projection Q.C.positiveElement

theorem retract (Y : C.h) : F.projection (F.inclusion Y) = Y := by
  apply Subtype.ext
  rw [F.project_eq,F.include_eq,e.symm_apply_apply]

theorem include_lie (H : Q.C.h) (x : L) :
    ⁅(j) H,e (x,0)⁆ = e (⁅(F.projection H).val,x⁆,0) := by
  apply e.symm.injective
  change e.symm ⁅(j) H,e (x,0)⁆ = e.symm (e (⁅(F.projection H).val,x⁆,0))
  rw [LieEquiv.map_lie,e.symm_apply_apply,e.symm_apply_apply,F.project_eq]
  exact Prod.ext rfl (lie_zero _)

/-- On the full Cartan of the Levi, a root of the factor is
extended by zero on the complementary summand. -/
theorem root_space {a : C.h → ℂ} {x : L} (hx : x ∈ rootSpace C.h a) :
    (e (x,0)).val ∈ rootSpace Q.C.h (a ∘ F.projection) := by
  apply weightSpace_le_genWeightSpace
  rw [mem_weightSpace]
  intro H
  have he := F.include_lie H x
  have hw : ⁅(F.projection H).val,x⁆ = a (F.projection H) • x :=
    IsKilling.lie_eq_smul_of_mem_rootSpace hx (F.projection H)
  rw [hw] at he
  have h : ⁅(j) H,e (x,0)⁆ = a (F.projection H) • e (x,0) := by
    have hh : (a (F.projection H) • x,(0 : S)) = a (F.projection H) • (x,(0 : S)) :=
      Prod.ext rfl (smul_zero _).symm
    exact he.trans ((congrArg e hh).trans (map_smul e _ _))
  exact congrArg Subtype.val h

/-- Regularity of the projected element follows from regularity
in the original root system. -/
theorem regular (α : C.h.root) : (α.val (H₀)).re ≠ 0 := by
  let b : Q.C.h → ℂ := α.val ∘ F.projection
  have hn : genWeightSpace (𝔤) b ≠ ⊥ := by
    obtain ⟨x,hx,h0⟩ := α.val.exists_ne_zero
    have hw : (e (x,0)).val ∈ genWeightSpace (𝔤) b := F.root_space hx
    intro hz
    rw [hz,LieSubmodule.mem_bot] at hw
    have he : e (x,0) = 0 := Subtype.ext hw
    exact h0 (congrArg Prod.fst (e.injective (he.trans e.map_zero.symm)))
  have hb : ¬ (⟨b,hn⟩ : Weight ℂ Q.C.h (𝔤)).IsZero := by
    intro h
    have ha : ¬ α.val.IsZero := by simpa [LieSubalgebra.root] using α.property
    apply ha
    funext x
    have hx : α.val (F.projection (F.inclusion x)) = 0 := congrFun h (F.inclusion x)
    rwa [F.retract] at hx
  exact Q.C.regular ⟨⟨b,hn⟩,by simpa [LieSubalgebra.root] using hb⟩

def chamber : PositiveCartan L := ⟨C.h,H₀,F.regular⟩

end CartanFactor
end ClassicalFPP
