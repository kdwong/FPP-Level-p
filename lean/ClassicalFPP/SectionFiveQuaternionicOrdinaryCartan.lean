import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalLevi
import ClassicalFPP.SectionFiveMinusculeRootCoordinates
import ClassicalFPP.InfinitesimalCharacter

/-! The full original Cartan in the prescribed ordinary quaternionic coordinates. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

private theorem exists_root_evaluation
    {g l : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l] [IsKilling ℂ l]
    (a : LieSubalgebra ℂ g) [a.IsCartanSubalgebra] [IsTriangularizable ℂ a g]
    (b : LieSubalgebra ℂ l) [b.IsCartanSubalgebra] [IsTriangularizable ℂ b l]
    (c : g ≃ₗ⁅ℂ⁆ l) (hmap : a.map c.toLieHom = b) (α : a.root) :
    ∃ β : b.root, ∀ H : a,
      β.val (c.ofSubalgebras a b hmap H) = α.val H := by
  obtain ⟨E, _, hspace, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a b c hmap
  refine ⟨E.indexEquiv α, fun H ↦ ?_⟩
  obtain ⟨X, hX, hXne⟩ := α.val.exists_ne_zero
  have hcX : c X ≠ 0 := fun h ↦ hXne (c.injective (h.trans c.map_zero.symm))
  have hY := (hspace α X).mpr hX
  have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
  have h₂ := IsKilling.lie_eq_smul_of_mem_rootSpace hY (c.ofSubalgebras a b hmap H)
  apply smul_left_injective ℂ hcX
  calc
    _ = ⁅c (H : g), c X⁆ := h₂.symm
    _ = c ⁅(H : g), X⁆ := (c.map_lie _ _).symm
    _ = _ := (congrArg c h₁).trans (c.map_smul _ _)

namespace SectionFive

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "E" => (quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square _ _)).trans (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "h₀" => minusculeCartan (I := A)

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The inverse image of the standard full Cartan under the prescribed
quaternionic complexification and ordinary symplectic coordinate equivalence. -/
def quaternionicOrdinaryFullCartan : LieSubalgebra ℂ G := (h₀).comap (E).toLieHom

theorem quaternionicOrdinaryFullCartan_map :
    (quaternionicOrdinaryFullCartan s m).map (E).toLieHom = h₀ := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact hY
  · intro hX
    exact ⟨(E).symm X, by simpa [quaternionicOrdinaryFullCartan] using hX,
      (E).apply_symm_apply X⟩

instance quaternionicOrdinaryFullCartan_isCartan :
    (quaternionicOrdinaryFullCartan s m).IsCartanSubalgebra := by
  have hm := Langlands.RootData.isCartanSubalgebra_map_of_lieEquiv (h₀) (E).symm
  have he : (h₀).map (E).symm.toLieHom = quaternionicOrdinaryFullCartan s m := by
    ext X
    constructor
    · rintro ⟨Y, hY, hYX⟩
      change (E) X ∈ h₀
      change (E).symm Y = X at hYX
      rw [← hYX, (E).apply_symm_apply]
      exact hY
    · intro hX
      exact ⟨(E) X, hX, (E).symm_apply_apply X⟩
  exact he ▸ hm

/-- The Cartan equivalence is the restriction of the same original Lie equivalence. -/
def quaternionicOrdinaryFullCartanEquiv :
    quaternionicOrdinaryFullCartan s m ≃ₗ⁅ℂ⁆ h₀ :=
  (E).ofSubalgebras _ _ (quaternionicOrdinaryFullCartan_map s m)

/-- The full Cartan element with the specified real defining coordinates. -/
def quaternionicOrdinaryFullCartanParameter (a : A → ℝ) : quaternionicOrdinaryFullCartan s m :=
  (quaternionicOrdinaryFullCartanEquiv s m).symm
    (minusculeCartanEquiv.symm (fun i ↦ (a i : ℂ)))

attribute [local irreducible] quaternionicOrdinaryFullCartan

/-- Every real diagonal with distinct signed coordinates is regular in
the actual original full Cartan. This follows from the Section 4 root
description transported through the original Lie equivalence. -/
theorem quaternionicOrdinaryFullCartanParameter_regular (a : A → ℝ)
    (ha : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) a)) :
    ∀ α : (quaternionicOrdinaryFullCartan s m).root,
      (α.val (quaternionicOrdinaryFullCartanParameter s m a)).re ≠ 0 := by
  intro α
  obtain ⟨β, hval⟩ := exists_root_evaluation
    (quaternionicOrdinaryFullCartan s m) (h₀) (E)
    (quaternionicOrdinaryFullCartan_map s m) α
  let T := quaternionicOrdinaryFullCartanParameter s m a
  obtain ⟨u, v, huv, hβ⟩ := minuscule_root_signed_coordinates (I := A) β
  have heval := hval T
  change β.val (quaternionicOrdinaryFullCartanEquiv s m T) = α.val T at heval
  rw [← heval, hβ]
  have hc : (fun i ↦ (quaternionicOrdinaryFullCartanEquiv s m T).val.val (.inl i) (.inl i)) =
      fun i ↦ (a i : ℂ) := by
    change minusculeCartanEquiv (quaternionicOrdinaryFullCartanEquiv s m T) = _
    simp only [T, quaternionicOrdinaryFullCartanParameter, LieEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [hc]
  have hreal (w : A ⊕ A) :
      (nativeSignedDiagonal (fun i ↦ (a i : ℂ)) w).re =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) a w := by
    cases w <;> simp [nativeSignedDiagonal, OrdinaryInduction.splitDiagonalWeights]
  rw [Complex.sub_re, hreal, hreal]
  exact sub_ne_zero.mpr (ha.ne huv)

/-- A positive Cartan of the original quaternionic group specified by a
regular real diagonal in the fixed ordinary coordinates. -/
def quaternionicOrdinaryPositiveCartan (a : A → ℝ)
    (ha : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) a)) : PositiveCartan G where
  h := quaternionicOrdinaryFullCartan s m
  positiveElement := quaternionicOrdinaryFullCartanParameter s m a
  regular := quaternionicOrdinaryFullCartanParameter_regular s m a ha

end SectionFive
end ClassicalFPP
