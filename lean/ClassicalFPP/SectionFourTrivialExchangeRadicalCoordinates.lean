import ClassicalFPP.SectionFourTrivialExchangeLieBlock

/-! Linear coordinates on the actual relative radical of a signed exchange. -/

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix TensorProduct
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n r : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (e : Fin r ⊕ I ≃ Fin n) (ε : Fin n → Bool) (x y : Fin n → ℝ)

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Ax" => Fin n ⊕ Fin n
local notation "A" => symplecticComplexification (I := Fin n)
local notation "σ" => exchangeSignedAxes ε
local notation "s" => exchangeAxisSign ε
local notation "a" i:arg => e (Sum.inl i)
local notation "J" => signedExchangeSymplecticLieBlock e ε
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) (I := Fin n)
local notation "W" => (LinearMap.range (lemma47SplitRelativeData x).radicalEmbedding ⊓
  (lemma47OriginalSplitLeviLie n y).toSubmodule : Submodule ℂ g)

variable (S : Fin r → Fin r → Prop)

local notation "wallSupport" =>
  (∀ i j : Fin n ⊕ Fin n, (w x (σ j) < w x (σ i) ∧ w y (σ i) = w y (σ j)) ↔
    ∃ p q : Fin r, S p q ∧
      ((i = .inl (a p) ∧ j = .inl (a q)) ∨ (i = .inr (a q) ∧ j = .inr (a p))))

/-- The signed Lie embedding takes an allowed relative root matrix
into the radical of the fine parabolic inside the coarse Levi. -/
theorem signedExchangeBlock_mem_relativeRadical (hwall : wallSupport) (Y : M)
    (hY : ∀ p q, Y p q ≠ 0 → S p q) : J Y ∈ W := by
  refine (splitRelativeWallRadical_mem_iff x y (J Y)).mpr ?_
  intro i j h
  obtain ⟨i, rfl⟩ := (σ).surjective i
  obtain ⟨j, rfl⟩ := (σ).surjective j
  refine (hwall i j).mpr ?_
  rw [signedExchangeSymplecticLieBlock_entry] at h
  have hn : (symplecticLeviMatrix (exchangeBlockMatrix e Y)) i j ≠ 0 := by
    intro hz
    exact h (by rw [hz, mul_zero])
  rcases i with i | i <;> rcases j with j | j
  · obtain ⟨p,q,hp,hq,hn⟩ := exchangeBlockMatrix_nonzero e Y i j hn
    exact ⟨p,q,hY p q hn,Or.inl ⟨congrArg Sum.inl hp, congrArg Sum.inl hq⟩⟩
  · exact (hn rfl).elim
  · exact (hn rfl).elim
  · change -exchangeBlockMatrix e Y j i ≠ 0 at hn
    obtain ⟨p,q,hp,hq,hn⟩ := exchangeBlockMatrix_nonzero e Y j i (neg_ne_zero.mp hn)
    exact ⟨p,q,hY p q hn,Or.inr ⟨congrArg Sum.inr hq, congrArg Sum.inr hp⟩⟩

/-- An injective parametrization of the active root matrices gives a
linear equivalence onto the original relative radical. -/
def signedExchangeRadicalCoordinates {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hwall : wallSupport) (K : V →ₗ[ℂ] M) (hK : Function.Injective K)
    (hK₁ : ∀ v p q, K v p q ≠ 0 → S p q)
    (hK₂ : ∀ Y : M, (∀ p q, Y p q ≠ 0 → S p q) → ∃ v, K v = Y) : V ≃ₗ[ℂ] ↥(W) :=
  LinearEquiv.ofBijective
    (((J).toLinearMap.comp K).codRestrict W
      (fun v ↦ signedExchangeBlock_mem_relativeRadical e ε x y S hwall (K v) (hK₁ v))) (by
    constructor
    · intro v v' h
      exact hK (signedExchangeSymplecticLieBlock_injective e ε (congrArg Subtype.val h))
    · intro X
      obtain ⟨Y, hY, hXY⟩ := exists_signedExchangeSymplecticLieBlock_of_support e ε S X.val
        (fun i j hn ↦ (hwall i j).mp ((splitRelativeWallRadical_mem_iff x y X.val).mp X.property _ _ hn))
      obtain ⟨v, rfl⟩ := hK₂ Y hY
      exact ⟨v, Subtype.ext hXY⟩)

theorem signedExchangeRadicalCoordinates_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hwall : wallSupport) (K : V →ₗ[ℂ] M) (hK : Function.Injective K)
    (hK₁ : ∀ v p q, K v p q ≠ 0 → S p q)
    (hK₂ : ∀ Y : M, (∀ p q, Y p q ≠ 0 → S p q) → ∃ v, K v = Y) (v : V) :
    (signedExchangeRadicalCoordinates e ε x y S hwall K hK hK₁ hK₂ v : g) = J (K v) := rfl

end ClassicalFPP.SectionFour