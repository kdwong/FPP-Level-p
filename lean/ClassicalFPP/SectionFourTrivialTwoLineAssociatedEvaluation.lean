import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialActualTwoLineLocalDifferential
import ClassicalFPP.SectionFourTrivialAssociatedFibreLie
import ClassicalFPP.SectionFourTrivialExchangeFibreTrace

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance] LieRing.ofAssociativeRing

private def HasAssociatedTwoLineEvaluation
    {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations L)
    (j : planeLie →ₗ⁅ℂ⁆ g) (u : ℂ) : Prop :=
  let V := (N.parameterFunctor χ hP).obj Z
  let ev := N.parameterEvaluation hP χ Z
  ∀ (Y : planeLie), Y.val 1 0 = 0 →
    ev.comp ((V.action.comp j) Y) = ((u + 1) * Y.val 0 0) • ev

variable {n m R j b : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin 2 ⊕ I ≃ Fin n) (ε : Fin n → Bool)
    (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ) (hg : ∀ k, 0 < g k) (hi : Function.Injective g)

local notation "Ax" => Fin n ⊕ Fin n
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "x" => lemma47SplitAxis I₀ f g
local notation "u" i:arg => exchangeSignedAxes ε (Sum.inl (e (Sum.inl i)))
local notation "B" a => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation "r" a => lemma47SplitCompactComplexRestriction a
local notation "p" a => lemma47OriginalSplitParabolicLie n a
local notation "l" a => lemma47OriginalSplitLeviLie n a
local notation "L" a => lemma47SplitLeviPair a
local notation "J" => signedExchangeSymplecticLieBlock e ε

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {a y : Fin n → ℝ}
    (hp : ∀ k₁ k₂ : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a k₁ =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) a k₂ ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f g) k₁ =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) f g) k₂)
    (φ : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐc[ℂ] (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hφ : φ.comp (lemma47SplitCompactComplexRestriction y) = lemma47SplitCompactComplexRestriction a)
    (hBa : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a))
    (hya : ∀ i j : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) a j)
    (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
        (exchangeSignedAxes ε (.inl (e (.inl (0 : Fin 2))))) =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
        (exchangeSignedAxes ε (.inl (e (.inl (1 : Fin 2))))))

local notation "N" => lemma47SplitWallNormalizedData a y φ hφ hBa hya
local notation "D" => ((p a).comap (l y).incl)
local notation "j₀" => lemma47TwoLineWallLie e ε y hc
local notation "κ" => exchangeSignedAxes ε
local notation "D₀" => Fin j ⊕ Fin b

/-- Projection to an original fine fibre that contains neither of the
two signed axes of either active line gives zero on the associated
Levi coefficient. -/
theorem lemma47AssociatedTwoLineWall_fibreLieHom_eq_zero
    (c : ℝ) (hno : ∀ i : Fin 2, w x (u i) ≠ c ∧ -w x (u i) ≠ c)
    (Y : planeLie) (hY : j₀ Y ∈ D) :
    lemma47SplitFibreLieHom x c ((samePartitionLeviHom x a hp)
      ((N).parabolicData.projection ⟨j₀ Y, hY⟩)) = 0 := by
  let X := lemma47SplitWallParabolicInclusion a y ⟨j₀ Y, hY⟩
  have hrel : J Y.val ∈ p a := X.property
  apply signedExchange_associatedFibreLieHom_eq_zero e ε x a hp c _ Y.val hrel
  intro i
  have h : w x (κ (.inr (e (.inl i)))) = -w x (u i) := by
    cases hε : ε (e (.inl i)) <;>
      simp [exchangeSignedAxes, OrdinaryInduction.splitDiagonalWeights, hε]
  exact ⟨(hno i).1, h.symm ▸ (hno i).2⟩

/-- Any two-line exchange along an associated fine flag has the normalized
triangular differential with its signed parameter. The inducing module
on the associated flag is carried from the prescribed module by its
canonical Levi identification. -/
theorem lemma47AssociatedTwoLineWall_prescribedEvaluation
    (hwall : ∀ i j : Ax, (w a (κ j) < w a (κ i) ∧ w y (κ i) = w y (κ j)) ↔
      (i = .inl (e (.inl 0)) ∧ j = .inl (e (.inl 1))) ∨
      (i = .inr (e (.inl 1)) ∧ j = .inr (e (.inl 0))))
    (hx : w a (u 1) < w a (u 0))
    (lines : Fin 2 → D₀) (sgn : Fin 2 → ℤ)
    (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1)
    (hgrade : ∀ i, w x (u i) = (sgn i : ℝ) * g (.inr (lines i)))
    (aNorm : ℕ) (k : Fin R → ℕ) (hk : ∀ j, 0 < k j)
    (H : Representations (originalSymplecticCartanPair m).pairCoordinates)
    (t : Lemma47SplitBlock R j b → ℂ)
    (Z : Representations (L a))
    (E : (lemma47SplitInducingCoefficient f g hg hi aNorm k hk H).V ≃ₗ[ℂ] Z.V)
    (hE : ∀ X v, E ((lemma47SplitInducingCoefficient f g hg hi aNorm k hk H).action
        (samePartitionLeviHom x a hp X) v) = Z.action X (E v)) :
    let hL := lemma47SplitWallLevi_preservesBracket y
    let ψ := (lemma47AssociatedDeterminantParameters f a t).pullbackAlong
      (lemma47SplitWallParabolicInclusion a y) (lemma47SplitWallParabolicInclusion_tangent a y φ hφ hBa)
      (lemma47SplitWallParabolicInclusion_adjoint a y φ hφ hBa)
    let u₀ := (sgn 0 : ℂ) * t (.inr (lines 0)) - (sgn 1 : ℂ) * t (.inr (lines 1))
    HasAssociatedTwoLineEvaluation («P» := L y) («L» := L a) (N) hL ψ Z j₀ u₀ := by
  classical
  intro hL ψ u₀
  unfold HasAssociatedTwoLineEvaluation
  have hbase (Y : planeLie) (hY : Y.val 1 0 = 0) (v : Z.V) :
      Z.action ((N).parabolicData.projection ⟨j₀ Y, lemma47TwoLineWallLie_upper e ε a y hc hx Y hY⟩) v = 0 := by
    let h := lemma47TwoLineWallLie_upper e ε a y hc hx Y hY
    let X := (N).parabolicData.projection ⟨j₀ Y, h⟩
    obtain ⟨v, rfl⟩ := E.surjective v
    change Z.action X (E v) = 0
    let V := lemma47SplitInducingCoefficient f g hg hi aNorm k hk H
    let X₀ := samePartitionLeviHom x a hp X
    have hz : V.action X₀ = 0 := by
      apply lemma47SplitInducingCoefficient_action_eq_zero f g hg hi aNorm k hk H X₀
      · intro j
        apply lemma47AssociatedTwoLineWall_fibreLieHom_eq_zero e ε f g hp φ hφ hBa hya hc _ _ Y h
        intro i
        rw [hgrade]
        have hn : g (.inr (lines i)) ≠ g (.inl j) := hi.ne Sum.inr_ne_inl
        rcases hsgn i with h₁ | h₁ <;> rw [h₁] <;> push_cast <;>
          simp only [one_mul, neg_mul, neg_neg] <;>
          exact ⟨by first | exact hn | linarith [hg (.inr (lines i)), hg (.inl j)],
            by first | exact hn | linarith [hg (.inr (lines i)), hg (.inl j)]⟩
      · apply lemma47AssociatedTwoLineWall_fibreLieHom_eq_zero e ε f g hp φ hφ hBa hya hc 0 _ Y h
        intro i
        rw [hgrade]
        have hn : (sgn i : ℝ) ≠ 0 := by rcases hsgn i with h₁ | h₁ <;> norm_num [h₁]
        have hm := mul_ne_zero hn (hg (.inr (lines i))).ne'
        exact ⟨hm, neg_ne_zero.mpr hm⟩
    have hzero := LinearMap.congr_fun hz v
    exact (hE X v).symm.trans ((congrArg E hzero).trans (map_zero E))
  apply twoLine_normalizedEvaluation_of_parabolic N hL ψ Z j₀ u₀
    (lemma47TwoLineWallLie_upper e ε a y hc hx) hbase
  intro Y hY
  let h := lemma47TwoLineWallLie_upper e ε a y hc hx Y hY
  rw [lemma47TwoLineWall_halfDensity e ε a y hc φ hφ hBa hya hwall Y hY h]
  let X : p a := lemma47SplitWallParabolicInclusion a y ⟨j₀ Y, h⟩
  have hY₀ : J Y.val ∈ p a := X.property
  have hX : X = ⟨J Y.val, hY₀⟩ := Subtype.ext rfl
  change Y.val 0 0 + (lemma47AssociatedDeterminantParameters f a t).differential X = _
  rw [hX, signedExchange_associatedDetParameter e ε x f g t a Y.val hY₀ rfl hp]
  have hsum (i : Fin 2) :
      (∑ c, ((if w x (u i) = g c then t c else 0) -
        (if -w x (u i) = g c then t c else 0))) = (sgn i : ℂ) * t (.inr (lines i)) := by
    rw [hgrade]
    rcases hsgn i with hs | hs
    · simpa [hs] using signedDeterminantFibreSum g hg hi t (.inr (lines i)) false
    · simpa [hs] using signedDeterminantFibreSum g hg hi t (.inr (lines i)) true
  simp only [hsum, Fin.sum_univ_two]
  have htrace := Y.property
  change Y.val.trace = 0 at htrace
  rw [Matrix.trace, Fin.sum_univ_two] at htrace
  change Y.val 0 0 + Y.val 1 1 = 0 at htrace
  have h11 : Y.val 1 1 = -Y.val 0 0 := by linear_combination htrace
  rw [h11]
  dsimp [u₀]
  ring

end ClassicalFPP.SectionFour
