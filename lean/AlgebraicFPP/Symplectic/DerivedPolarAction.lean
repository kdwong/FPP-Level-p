import AlgebraicFPP.Symplectic.PolarCharacter
import AlgebraicFPP.NormalizerCharacter
import ClassicalFPP.ParabolicLeviDerivedCharacter

/-! Automorphisms acting on the infinitesimal character of a derived Levi. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

theorem stable_map [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L)
    (f : L ≃ₗ⁅ℂ⁆ L) (h : ∀ X ∈ H, f X ∈ H) : H.map f.toLieHom = H := by
  let u : H →ₗ[ℂ] H := (f.toLinearEquiv.toLinearMap.comp H.toSubmodule.subtype).codRestrict H.toSubmodule
    (fun X ↦ h X X.property)
  have hi : Function.Injective u := fun X Y he ↦ Subtype.ext (f.injective (congrArg Subtype.val he))
  ext X
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact h Y hY
  intro hX
  obtain ⟨Y,he⟩ := LinearMap.surjective_of_injective hi ⟨X,hX⟩
  exact ⟨Y,Y.property,congrArg Subtype.val he⟩

theorem derived_mem (f : L ≃ₗ⁅ℂ⁆ L) {x : L} (hx : x ∈ derivedSeries ℂ L 1) :
    f x ∈ derivedSeries ℂ L 1 :=
  LieIdeal.derivedSeries_map_le (f := f.toLieHom) 1 (LieIdeal.mem_map hx)

def derivedEquiv (f : L ≃ₗ⁅ℂ⁆ L) :
    derivedSeries ℂ L 1 ≃ₗ⁅ℂ⁆ derivedSeries ℂ L 1 where
  toFun X := ⟨f X.val,derived_mem f X.property⟩
  invFun X := ⟨f.symm X.val,derived_mem f.symm X.property⟩
  left_inv X := Subtype.ext (f.symm_apply_apply X.val)
  right_inv X := Subtype.ext (f.apply_symm_apply X.val)
  map_add' X Y := Subtype.ext (map_add f X.val Y.val)
  map_smul' a X := Subtype.ext (map_smul f a X.val)
  map_lie' {X Y} := Subtype.ext (f.map_lie X.val Y.val)

attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)
  (κ : Q.l ≃ₗ⁅ℂ⁆ Q.l) (hκ : ∀ X ∈ Q.leviCartan, κ X ∈ Q.leviCartan)
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "D" => Q.leviDerived
local notation "C" => Q.leviDerivedPositiveCartan
local notation "a" => Q.leviDerivedCartanInclusion.toLinearMap

def cartanAction : Q.C.h →ₗ[ℂ] Q.C.h where
  toFun H := ⟨(κ ((j) H)).val, hκ _ H.property⟩
  map_add' X Y := by
    apply Subtype.ext
    change (κ ((j) (X+Y))).val = (κ ((j) X) + κ ((j) Y)).val
    rw [map_add,map_add]
  map_smul' c X := by
    apply Subtype.ext
    change (κ ((j) (c • X))).val = (c • κ ((j) X)).val
    rw [map_smul,map_smul]

variable [Q.ambientPair.Presentation]

include hκ in
/-- The character on the derived Levi is invariant under the
induced automorphism of its Cartan. No ordering of its roots is used. -/
theorem derived_character (X : Representations.{0} Q.leviPair)
    (lam : Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X lam)
    (T : Q.l) (v : X.V) (p : X.V →ₗ[ℂ] V) (hn : p v ≠ 0)
    (ht : Transverse κ T (commonScalars κ X.action v p)) :
    (C).centralCharacter (lam.comp (a)) =
      (C).centralCharacter ((lam.comp (cartanAction Q κ hκ)).comp (a)) := by
  let e := derivedEquiv κ
  have he : ∀ x : (D), κ ((D).incl x) = (D).incl (e x) := fun _ ↦ rfl
  have hc : (C).h.map e.toLieHom = (C).h :=
    stable_map _ e (fun x hx ↦ hκ x.val hx)
  have hd := (Q.hasLeviInfinitesimalCharacter_restrictions X lam hχ).1
  have h := character_fixed κ T X.action v p (D).incl e hn ht he hd
  rw [(C).normalizer_character e hc] at h
  exact h.symm

end ClassicalFPP.PolarRestriction
