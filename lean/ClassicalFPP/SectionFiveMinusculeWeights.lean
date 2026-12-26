import ClassicalFPP.SectionFiveMinusculeCartan
import ClassicalFPP.SectionFiveMinusculeLie

/-! Coordinates and defining weights of the actual complex symplectic Cartan. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "𝔤" => LieAlgebra.Symplectic.sp I ℂ
local notation "𝔥" => minusculeCartan (I := I)

theorem minusculeCartan_diagonal (a : I → ℂ) :
    SectionFour.symplecticLevi (Matrix.diagonal a) ∈ 𝔥 := by
  apply (minusculeCartan_mem_iff _).mpr
  intro p q hpq
  cases p <;> cases q <;>
    simp_all [SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      Matrix.fromBlocks, Matrix.diagonal, eq_comm]

theorem minusculeCartan_eq_levi (H : 𝔥) :
    H.val = SectionFour.symplecticLevi (Matrix.diagonal (fun i ↦ H.val.val (.inl i) (.inl i))) := by
  have hdiag := (minusculeCartan_mem_iff H.val).mp H.property
  have hd (p : ℂ →ₗ[ℝ] ℝ) : (SectionFour.symplecticComplexPart p H.val).val.IsDiag := by
    intro i j hij
    change p (H.val.val i j) = 0
    rw [hdiag hij, map_zero]
  have hr := diagonal_eq_symplecticDiagonalCoordinate
    (SectionFour.symplecticComplexPart Complex.reLm H.val) (hd Complex.reLm)
  have hi := diagonal_eq_symplecticDiagonalCoordinate
    (SectionFour.symplecticComplexPart Complex.imLm H.val) (hd Complex.imLm)
  apply Subtype.ext
  ext p q
  apply Complex.ext
  · have h := congrArg (fun A ↦ A p q) hr
    cases p <;> cases q <;> rename_i i j <;> by_cases hij : i = j <;>
      simpa [SectionFour.symplecticComplexPart, Langlands.signedDiagonalCoordinate,
        SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
        Matrix.diagonal_transpose, Matrix.fromBlocks, Matrix.diagonal, hij, eq_comm] using h
  · have h := congrArg (fun A ↦ A p q) hi
    cases p <;> cases q <;> rename_i i j <;> by_cases hij : i = j <;>
      simpa [SectionFour.symplecticComplexPart, Langlands.signedDiagonalCoordinate,
        SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
        Matrix.diagonal_transpose, Matrix.fromBlocks, Matrix.diagonal, hij, eq_comm] using h

def minusculeCartanCoordinates : 𝔥 →ₗ[ℂ] (I → ℂ) where
  toFun H i := H.val.val (.inl i) (.inl i)
  map_add' X Y := by ext i; rfl
  map_smul' c X := by ext i; rfl

def minusculeCartanEquiv : 𝔥 ≃ₗ[ℂ] (I → ℂ) := by
  refine LinearEquiv.ofBijective minusculeCartanCoordinates ⟨?_, ?_⟩
  · intro X Y h
    apply Subtype.ext
    rw [minusculeCartan_eq_levi X, minusculeCartan_eq_levi Y]
    exact congrArg (fun a ↦ SectionFour.symplecticLevi (Matrix.diagonal a)) h
  · intro a
    refine ⟨⟨_, minusculeCartan_diagonal a⟩, ?_⟩
    ext i
    simp [minusculeCartanCoordinates, SectionFour.symplecticLevi,
      SectionFour.symplecticLeviMatrix, Matrix.fromBlocks]

def minusculeCartanCoordinate (i : I) : Module.Dual ℂ 𝔥 :=
  (LinearMap.proj i).comp minusculeCartanCoordinates

@[simp] theorem minusculeCartanCoordinate_apply (i : I) (H : 𝔥) :
    minusculeCartanCoordinate i H = H.val.val (.inl i) (.inl i) := rfl

def minusculeSignedWeight : I ⊕ I → Module.Dual ℂ 𝔥 :=
  Sum.elim minusculeCartanCoordinate (fun i ↦ -minusculeCartanCoordinate i)

theorem minusculeDefining_weight (H : 𝔥) (s : I ⊕ I) :
    minusculeDefiningLieHom H.val (Pi.single s 1) =
      minusculeSignedWeight s H • Pi.single s 1 := by
  change H.val.val.toLin' (Pi.single s 1) = _
  rw [minusculeCartan_eq_levi H]
  have h := minuscule_basis_weight (fun i ↦ H.val.val (.inl i) (.inl i)) s
  cases s <;> simpa only [minusculeSignedWeight, minusculeCartanCoordinate_apply,
    Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply] using h

theorem minusculeDifferenceRoot_weight (i j : I) :
    minusculeDifferenceRoot i j ∈ LieModule.weightSpace 𝔤
      ((minusculeCartanCoordinate i - minusculeCartanCoordinate j : Module.Dual ℂ 𝔥) : 𝔥 → ℂ) := by
  apply (LieModule.mem_weightSpace _ _).mpr
  intro H
  change ⁅H.val, minusculeDifferenceRoot i j⁆ = _
  rw [minusculeCartan_eq_levi H, minusculeDifferenceRoot_cartan]
  rfl

theorem minusculeLongRoot_weight (i : I) :
    minusculeLongRoot i ∈ LieModule.weightSpace 𝔤
      (((2 : ℂ) • minusculeCartanCoordinate i : Module.Dual ℂ 𝔥) : 𝔥 → ℂ) := by
  apply (LieModule.mem_weightSpace _ _).mpr
  intro H
  change ⁅H.val, minusculeLongRoot i⁆ = _
  rw [minusculeCartan_eq_levi H, minusculeLongRoot_cartan]
  rfl

theorem minusculeCartan_normalizes_positive (n : ℕ)
    (H : minusculeCartan (I := Fin (n + 1)))
    {X : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ} (hX : X ∈ minusculePositiveAlgebra n) :
    ⁅H.val, X⁆ ∈ minusculePositiveAlgebra n := by
  rw [minusculeCartan_eq_levi H]
  exact minusculePositiveAlgebra_cartan n _ hX

end ClassicalFPP.SectionFive
