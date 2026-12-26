import ClassicalFPP.SectionFiveResidualShift
import ClassicalFPP.SectionFiveQuaternionicGradedParabolic
import ClassicalFPP.SectionFiveQuaternionicGradedRootAlgebras
import ClassicalFPP.SectionFiveQuaternionicGradedProjectionProperties
import ClassicalFPP.CartanGradingEigenspaces

/-! The original root parabolic and Levi determined by the residual site cutoff. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A positive coordinate suffices for properness; other grading
coordinates may be zero. -/
theorem quaternionicGradedParabolic_proper_of_coordinate
    {I : Type*} [Fintype I] [DecidableEq I]
    (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (a : I → ℝ) (i : I) (hi : 0 < a i) :
    quaternionicGradedParabolic ε hε a ≠ ⊤ := by
  let h := minusculeCartan (I := I)
  let H := symplecticDiagonalParameter a
  let E := quaternionicSymplecticComplexification ε hε
  let Z := minusculeNegativeLongRoot i
  have hZ : Z ≠ 0 := by
    intro hz
    have he := congrArg (fun Y : LieAlgebra.Symplectic.sp I ℂ ↦ Y.val (.inr i) (.inl i)) hz
    norm_num [Z, minusculeNegativeLongRoot] at he
  have he : ⁅(-H : h).val, Z⁆ = (2 * (a i : ℂ)) • Z := by
    change ⁅-(SectionFour.symplecticLevi (Matrix.diagonal (fun j ↦ (a j : ℂ)))), Z⁆ = _
    rw [neg_lie, minusculeNegativeLongRoot_cartan, ← neg_smul]
    congr 1
    ring
  have hn : Z ∈ positiveRootSubalgebra h (-H) :=
    cartanGrading_positive_eigenspace_le h (-H) (2 * (a i : ℂ))
      (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hi)
      (Module.End.mem_eigenspace_iff.mpr he)
  have hd : Disjoint (positiveRootSubalgebra h (-H)).toSubmodule
      (nonnegativeRootSubalgebra h H).toSubmodule := by
    simpa only [neg_neg] using (isCompl_positive_nonpositive_rootSubalgebra h (-H)).disjoint
  intro ht
  have hp : E.symm Z ∈ quaternionicGradedParabolic ε hε a := by rw [ht]; trivial
  change E (E.symm Z) ∈ nonnegativeRootSubalgebra h H at hp
  rw [E.apply_symm_apply] at hp
  exact hZ (Submodule.disjoint_def.mp hd Z hn hp)

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε

/-- The real grading coordinates are zero on the retained sites and one
on the exterior sites. -/
def quaternionicResidualRealGradingCoordinates (α : Weight p) (β : Weight q) :
    Fin p ⊕ Fin q → ℝ :=
  fun i ↦ if Sum.elim (site α) (site β) i ≤ 2 * zeroLength α + 1 then 0 else 1

theorem quaternionicResidualRealGradingCoordinates_complex (α : Weight p) (β : Weight q) :
    (fun i ↦ (quaternionicResidualRealGradingCoordinates α β i : ℂ)) =
      quaternionicResidualGradingCoordinates α β := by
  funext i
  simp only [quaternionicResidualRealGradingCoordinates, quaternionicResidualGradingCoordinates]
  split_ifs <;> rfl

/-- The root parabolic in the original quaternionic real form determined
by the cutoff of Proposition 5.2. -/
def quaternionicResidualParabolic (α : Weight p) (β : Weight q) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  quaternionicGradedParabolic ε hε (quaternionicResidualRealGradingCoordinates α β)

/-- The zero-grade Levi of the residual cutoff parabolic. -/
def quaternionicResidualLevi (α : Weight p) (β : Weight q) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  quaternionicGradedLevi ε hε (quaternionicResidualRealGradingCoordinates α β)

/-- The positive-grade radical of the residual cutoff parabolic. -/
def quaternionicResidualRadical (α : Weight p) (β : Weight q) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  quaternionicGradedRadical ε hε (quaternionicResidualRealGradingCoordinates α β)

theorem quaternionicResidualParabolic_theta (α : Weight p) (β : Weight q)
    (X : ℂ ⊗[ℝ] g₀) :
    complexificationLieEquiv (quaternionicSymplecticCartan ε hε) X ∈
      quaternionicResidualParabolic α β ↔ X ∈ quaternionicResidualParabolic α β :=
  quaternionicGradedParabolic_theta ε hε _ X

theorem quaternionicResidualParabolic_levi_sup_radical (α : Weight p) (β : Weight q) :
    (quaternionicResidualParabolic α β).toSubmodule =
      (quaternionicResidualLevi α β).toSubmodule ⊔
        (quaternionicResidualRadical α β).toSubmodule :=
  quaternionicGradedParabolic_levi_sup_radical ε hε _

theorem quaternionicResidualParabolic_eq_fullRoot (α : Weight p) (β : Weight q) :
    quaternionicResidualParabolic α β =
      nonnegativeRootSubalgebra (quaternionicFullCartan ε hε)
        (quaternionicFullCartanParameter ε hε (quaternionicResidualRealGradingCoordinates α β)) :=
  quaternionicGradedParabolic_eq_fullRoot ε hε _

theorem quaternionicResidualParabolic_proper (α : Weight p) (β : Weight q)
    (i : Fin p ⊕ Fin q)
    (hi : 2 * zeroLength α + 1 < Sum.elim (site α) (site β) i) :
    quaternionicResidualParabolic α β ≠ ⊤ := by
  apply quaternionicGradedParabolic_proper_of_coordinate ε hε _ i
  simp only [quaternionicResidualRealGradingCoordinates, if_neg (not_le.mpr hi)]
  norm_num

/-- The Levi projection is the existing zero-grade projection for this
specific cutoff, rather than a supplied choice. -/
def quaternionicResidualLeviProjection (α : Weight p) (β : Weight q) :
    quaternionicResidualParabolic α β →ₗ⁅ℂ⁆ quaternionicResidualLevi α β :=
  quaternionicGradedLeviProjection ε hε (quaternionicResidualRealGradingCoordinates α β)

theorem quaternionicResidualLeviProjection_kernel (α : Weight p) (β : Weight q)
    (X : quaternionicResidualParabolic α β) :
    quaternionicResidualLeviProjection α β X = 0 ↔
      (X : ℂ ⊗[ℝ] g₀) ∈ quaternionicResidualRadical α β :=
  quaternionicGradedLeviProjection_kernel ε hε _ X

end ClassicalFPP.SectionFive
