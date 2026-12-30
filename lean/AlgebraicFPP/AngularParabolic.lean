import AlgebraicFPP.AngularRootLines

/-! Restriction of a scalar parabolic character to the Cartan and
its vanishing on the positive root spaces. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

theorem reverse_positive (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ T : C.h, θ T.val = -T.val)
    (T : C.h) {x : g} (hx : x ∈ positive C T) : θ x ∈ positive C (-T) := by
  rw [positive_eq] at hx
  induction hx using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | mem a y hy =>
    induction hy using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | mem ha z hz =>
      have h : 0 < ((-a) (-T)).re := by rw [LinearMap.neg_apply, map_neg, neg_neg]; exact ha
      exact space_le_positive C (-T) h (reverse_space C θ hθ (a := a) hz)

variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (T : C.h) (j : l →ₗ⁅ℂ⁆ g) (φ : l →ₗ[ℂ] ℂ) (lam₀ : Dual ℂ C.h)

/-- The conditions on the image of a parabolic inclusion and the
restriction of its scalar character to the Cartan. -/
structure ParabolicCharacter : Prop where
  injective : Function.Injective j
  kills : ∀ X Y : l, φ ⁅X,Y⁆ = 0
  cartan : ∀ H : C.h, ∃ X, j X = H.val ∧ φ X = lam₀ H
  positive_le : positive C T ≤ j.range.toSubmodule
  decomposition : ∀ X, ∃ H : C.h, j X - H.val ∈ positive C T

namespace ParabolicCharacter
variable {C T j φ lam₀} (h : ParabolicCharacter C T j φ lam₀)

include h in
theorem positive_lift (x : g) (hx : x ∈ positive C T) :
    ∃ X, j X = x ∧ φ X = 0 := by
  rw [positive_eq] at hx
  induction hx using Submodule.iSup_induction' with
  | zero => exact ⟨0,map_zero _,map_zero _⟩
  | add x y _ _ a b =>
    obtain ⟨X,rfl,hX⟩ := a
    obtain ⟨Y,rfl,hY⟩ := b
    exact ⟨X+Y,map_add _ _ _,by rw [map_add,hX,hY,add_zero]⟩
  | mem a y hy =>
    induction hy using Submodule.iSup_induction' with
    | zero => exact ⟨0,map_zero _,map_zero _⟩
    | add x y _ _ a b =>
      obtain ⟨X,rfl,hX⟩ := a
      obtain ⟨Y,rfl,hY⟩ := b
      exact ⟨X+Y,map_add _ _ _,by rw [map_add,hX,hY,add_zero]⟩
    | mem ha z hz =>
      obtain ⟨Z,hZ⟩ := h.positive_le (space_le_positive C T ha hz)
      change j Z = z at hZ
      obtain ⟨U,hU,_⟩ := h.cartan T
      have hb : ⁅U,Z⁆ = a T • Z := by
        apply h.injective
        rw [LieHom.map_lie, hU, hZ, map_smul, hZ]
        exact space_bracket C (a := a) hz T
      have h₀ : a T ≠ 0 := fun he ↦ ha.ne (by rw [he,Complex.zero_re])
      have he := h.kills U Z
      rw [hb, map_smul, smul_eq_mul] at he
      exact ⟨Z,hZ,(mul_eq_zero.mp he).resolve_left h₀⟩

include h in
theorem equations {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : g →ₗ⁅ℂ⁆ End ℂ V) (e : V →ₗ[ℂ] W) :
    (∀ X v, e (ρ (j X) v) = φ X • e v) ↔
      (∀ H : C.h, ∀ v, e (ρ H.val v) = lam₀ H • e v) ∧
      (∀ Y ∈ positive C T, ∀ v, e (ρ Y v) = 0) := by
  constructor
  · intro he
    constructor
    · intro H v
      obtain ⟨X,hX,hφ⟩ := h.cartan H
      rw [← hX, he, hφ]
    · intro Y hY v
      obtain ⟨X,hX,hφ⟩ := h.positive_lift Y hY
      rw [← hX, he, hφ, zero_smul]
  · rintro ⟨ha,hn⟩ X v
    obtain ⟨H,hH⟩ := h.decomposition X
    obtain ⟨U,hU,hu⟩ := h.cartan H
    obtain ⟨Y,hY,hy⟩ := h.positive_lift _ hH
    have he : X = U + Y := by
      apply h.injective
      rw [map_add,hY,hU]
      abel
    have h₀ := hn _ hH v
    rw [← hY] at h₀
    rw [he, map_add, map_add, LinearMap.add_apply, map_add, hU, ha, h₀, add_zero,
      map_add, hu, hy, add_zero]

include h in
/-- Twisting the inclusion sends the positive chamber to the
negative chamber and negates the Cartan character. -/
theorem reverse (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ Y : C.h, θ Y.val = -Y.val)
    (h₂ : ∀ x, θ (θ x) = x) :
    ParabolicCharacter C (-T) (θ.toLieHom.comp j) φ (-lam₀) := by
  refine ⟨θ.injective.comp h.injective, h.kills, ?_, ?_, ?_⟩
  · intro Y
    obtain ⟨X,hX,hφ⟩ := h.cartan (-Y)
    refine ⟨X, ?_, ?_⟩
    · change θ (j X) = Y.val
      rw [hX, hθ]
      exact neg_neg Y.val
    · rw [hφ, map_neg, LinearMap.neg_apply]
  · intro y hy
    have ht := reverse_positive C θ hθ (-T) hy
    rw [neg_neg] at ht
    obtain ⟨X,hX⟩ := h.positive_le ht
    exact ⟨X, (congrArg θ hX).trans (h₂ y)⟩
  · intro X
    obtain ⟨H,hH⟩ := h.decomposition X
    refine ⟨-H, ?_⟩
    have he := reverse_positive C θ hθ T hH
    rw [map_sub, hθ] at he
    exact he

end ParabolicCharacter
end ClassicalFPP.OrdinaryInduction.Angular
