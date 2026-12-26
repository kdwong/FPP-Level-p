import ClassicalFPP.SectionFiveQuaternionicOrdinaryBorel
import ClassicalFPP.SectionFiveMinusculeCoroots

/-! The noncentral Cartan directions are commutators in the original ordinary parabolic. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "g" => Symplectic.sp A ℂ
local notation "E" => (quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square _ _)).trans (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "e" => quaternionicOrdinaryFullCartanEquiv s m
local notation "d" => quaternionicResidualRegularParameters s
local notation "Hₛ" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "H₀" => quaternionicOrdinaryCanonicalSplitLieElement s m d
local notation "a" => fun i : A ↦ (quaternionicOrdinaryCanonicalSplitWeights s m d i : ℂ)
local notation "p" => quaternionicResidualOrdinaryParabolic s m d

/-- A defining coordinate vector in the original full Cartan. -/
def quaternionicOrdinaryCartanAxis (i : A) : h :=
  (quaternionicOrdinaryCartanCoordinates s m).symm (Pi.single i 1)

@[simp] theorem quaternionicOrdinaryCartanAxis_coordinates (i : A) :
    quaternionicOrdinaryCartanCoordinates s m (quaternionicOrdinaryCartanAxis s m i) =
      Pi.single i 1 :=
  (quaternionicOrdinaryCartanCoordinates s m).apply_symm_apply _

/-- The same coordinate vector is the already prescribed standard symplectic diagonal. -/
theorem quaternionicOrdinaryCartanAxis_image (i : A) :
    (E) (quaternionicOrdinaryCartanAxis s m i).val = (minusculeDiagonal (Pi.single i 1)).val := by
  have he : (e) (quaternionicOrdinaryCartanAxis s m i) = minusculeDiagonal (Pi.single i 1) := by
    apply minusculeCartanEquiv.injective
    change quaternionicOrdinaryCartanCoordinates s m (quaternionicOrdinaryCartanAxis s m i) = _
    rw [quaternionicOrdinaryCartanAxis_coordinates]
    funext j
    exact (minusculeCartanCoordinate_diagonal j _).symm
  exact congrArg Subtype.val he

private theorem original_split_image : (E) Hₛ = H₀ := by
  apply Subtype.ext
  exact (quaternionicOrdinarySplitElement_matrix s m).trans
    (quaternionicOrdinaryCanonicalLieEquiv_split s m d).symm

private theorem canonical_split_diagonal : H₀ = symplecticLevi (Matrix.diagonal a) := by
  apply Subtype.ext
  change (quaternionicOrdinaryCanonicalLieEquiv s m (quaternionicResidualSplitElement s m d).val).val = _
  rw [quaternionicOrdinaryCanonicalLieEquiv_split, symplecticLevi_diagonal_matrix]
  congr 1
  funext u
  cases u <;> simp [quaternionicOrdinaryCanonicalSplitEigenvalues,
    OrdinaryInduction.splitDiagonalWeights, nativeSignedDiagonal]

private def zeroGradeParabolicLift (X : g) (hX : ⁅H₀, X⁆ = 0) : p :=
  ⟨(E).symm X, by
    apply adjointCentralizer_le_nonnegative Hₛ
    change ⁅Hₛ, (E).symm X⁆ = 0
    apply (E).injective
    exact ((E).map_lie _ _).trans
      ((congrArg₂ (fun U V : g ↦ ⁅U, V⁆) (original_split_image s m)
        ((E).apply_symm_apply X)).trans (hX.trans (E).map_zero.symm))⟩

/-- Every residual coordinate vector is a commutator of two elements
of the actual original ordinary parabolic. -/
theorem quaternionicOrdinaryResidualAxis_commutator (j : Fin m) :
    ∃ X Y : p, (⁅X, Y⁆ : p).val = (quaternionicOrdinaryCartanAxis s m (.inl j)).val := by
  have hX : ⁅H₀, minusculeLongRoot (Sum.inl j : A)⁆ = 0 := by
    rw [canonical_split_diagonal, minusculeLongRoot_cartan]
    simp [quaternionicOrdinaryCanonicalSplitWeights]
  have hY : ⁅H₀, minusculeNegativeLongRoot (Sum.inl j : A)⁆ = 0 := by
    rw [canonical_split_diagonal, minusculeNegativeLongRoot_cartan]
    simp [quaternionicOrdinaryCanonicalSplitWeights]
  refine ⟨zeroGradeParabolicLift s m _ hX, zeroGradeParabolicLift s m _ hY, ?_⟩
  apply (E).injective
  change (E) ⁅(E).symm (minusculeLongRoot (Sum.inl j : A)),
    (E).symm (minusculeNegativeLongRoot (Sum.inl j : A))⁆ = _
  rw [(E).map_lie, (E).apply_symm_apply, (E).apply_symm_apply,
    minusculeLongRoot_bracket]
  exact (quaternionicOrdinaryCartanAxis_image s m (.inl j)).symm

/-- The difference of the two Cartan coordinates in a line is a
commutator in the same actual original ordinary parabolic. -/
theorem quaternionicOrdinaryLineAxisDifference_commutator (i : Fin s) :
    ∃ X Y : p, (⁅X, Y⁆ : p).val =
      (quaternionicOrdinaryCartanAxis s m (.inr (.inl i)) -
        quaternionicOrdinaryCartanAxis s m (.inr (.inr i))).val := by
  let u : A := .inr (.inl i)
  let v : A := .inr (.inr i)
  have hX : ⁅H₀, minusculeDifferenceRoot u v⁆ = 0 := by
    rw [canonical_split_diagonal, minusculeDifferenceRoot_cartan]
    simp [u, v, quaternionicOrdinaryCanonicalSplitWeights]
  have hY : ⁅H₀, minusculeDifferenceRoot v u⁆ = 0 := by
    rw [canonical_split_diagonal, minusculeDifferenceRoot_cartan]
    simp [u, v, quaternionicOrdinaryCanonicalSplitWeights]
  refine ⟨zeroGradeParabolicLift s m _ hX, zeroGradeParabolicLift s m _ hY, ?_⟩
  apply (E).injective
  change (E) ⁅(E).symm (minusculeDifferenceRoot u v),
    (E).symm (minusculeDifferenceRoot v u)⁆ = (E)
      ((quaternionicOrdinaryCartanAxis s m u).val - (quaternionicOrdinaryCartanAxis s m v).val)
  rw [(E).map_lie, (E).apply_symm_apply, (E).apply_symm_apply,
    minusculeDifferenceRoot_bracket, map_sub,
    quaternionicOrdinaryCartanAxis_image, quaternionicOrdinaryCartanAxis_image]
  change symplecticLevi (Matrix.diagonal (Pi.single u 1 - Pi.single v 1)) =
    symplecticLevi (Matrix.diagonal (Pi.single u 1)) - symplecticLevi (Matrix.diagonal (Pi.single v 1))
  calc
    _ = symplecticLevi (Matrix.diagonal (Pi.single u 1) - Matrix.diagonal (Pi.single v 1)) :=
      congrArg (fun M : Matrix A A ℂ ↦ symplecticLevi M)
        (map_sub (Matrix.diagonalAddMonoidHom A ℂ) (Pi.single u 1) (Pi.single v 1))
    _ = _ := (symplecticLevi (I := A)).map_sub _ _

end ClassicalFPP.SectionFive
