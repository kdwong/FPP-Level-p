import ClassicalFPP.SectionFourTrivialDescendingWallSequence
import ClassicalFPP.SectionFourTrivialAssociatedCoefficient

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}

/-- The original parabolic, followed by the descending sequence from the
intermediate parabolic to the opposite parabolic. -/
def prescribedComplementaryFlags
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ) (S : Finset (Fin b))
    (s : ComplementaryWallSequence
      (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) (S.map (plateauTrivialLineAxis e)))
    (p : Option (Fin ((complementaryWallTimes
      (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) (S.map (plateauTrivialLineAxis e))).card + 1))) :
    Fin n → ℝ :=
  match p with
  | none => lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g
  | some i => s.descendingFlag i

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation:max "w" a:arg i:arg =>
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P" => originalSymplecticCartanPair n

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ)
    (hg : ∀ j, 0 < g j) (hi : Function.Injective g) (S : Finset (Fin b))

local notation:max "originalFlag" frame:arg grades:arg =>
  (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) frame grades)
local notation:max "movingAxes" frame:arg lines:arg =>
  (Finset.map (plateauTrivialLineAxis frame) lines)
local notation:max "stageIndex" frame:arg grades:arg lines:arg =>
  (Option (Fin ((complementaryWallTimes (originalFlag frame grades) (movingAxes frame lines)).card + 1)))
local notation:max "Refines" frame:arg grades:arg lines:arg =>
  (∀ a₁ a₂ : Ax,
    w (trivialLineMovingGrading (movingAxes frame lines)) a₁ <
      w (trivialLineMovingGrading (movingAxes frame lines)) a₂ →
        w (originalFlag frame grades) a₁ < w (originalFlag frame grades) a₂)

theorem prescribedComplementaryFlags_associated
    (s : ComplementaryWallSequence (originalFlag e g) (movingAxes e S))
    (href : Refines e g S) (p : stageIndex e g S) (a₁ a₂ : Ax) :
    w (prescribedComplementaryFlags e g S s p) a₁ = w (prescribedComplementaryFlags e g S s p) a₂ ↔
      w (originalFlag e g) a₁ = w (originalFlag e g) a₂ := by
  cases p with
  | none => rfl
  | some k =>
    change w (s.descendingFlag k) a₁ = w (s.descendingFlag k) a₂ ↔
      w (originalFlag e g) a₁ = w (originalFlag e g) a₂
    exact s.chamber_sameEigenspaces href k.rev a₁ a₂

/-- The original inducing coefficient as a module for one fine Levi.
The compact isomorphism is over the original compact group, and the
Lie map is the inclusion of the same Levi in the original Lie algebra. -/
structure AssociatedFineCoefficient
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ) (y : Fin n → ℝ)
    (hpart : let original := lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g
      ∀ a₁ a₂ : Ax, w y a₁ = w y a₂ ↔ w original a₁ = w original a₂)
    (Z : Representations.{0} (L (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g))) where
  inducing : Representations.{0} (L y)
  compact : (B (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)) ≃ₐc[ℂ] (B y)
  equiv : Z.V ≃ₗ[ℂ] inducing.V
  restriction : compact.toBialgHom.comp (r (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)) = r y
  lie : ∀ Y v, equiv (Z.action
      (samePartitionLeviHom (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) y hpart Y) v) =
      inducing.action Y (equiv v)
  coact : inducing.coact.comp equiv.toLinearMap =
    (TensorProduct.map equiv.toLinearMap compact.toBialgHom.toAlgHom.toLinearMap).comp Z.coact

theorem AssociatedFineCoefficient.atPoint
    {y : Fin n → ℝ}
    {hpart : ∀ a₁ a₂ : Ax, w y a₁ = w y a₂ ↔ w (originalFlag e g) a₁ = w (originalFlag e g) a₂}
    {Z : Representations.{0} (L (originalFlag e g))}
    (D : AssociatedFineCoefficient (n := n) (m := m) (R := R) (j := j) (b := b) e g y hpart Z)
    (p : (B y) →ₐ[ℂ] ℂ) (v : Z.V) :
    atPoint p D.inducing.coaction (D.equiv v) =
      D.equiv (atPoint (p.comp D.compact.toBialgHom.toAlgHom) Z.coaction v) := by
  change LinearMap.tensorComponent p.toLinearMap (D.inducing.coact (D.equiv v)) =
    D.equiv (LinearMap.tensorComponent
      (p.comp D.compact.toBialgHom.toAlgHom).toLinearMap (Z.coact v))
  have hcoact := LinearMap.congr_fun D.coact v
  change D.inducing.coact (D.equiv v) =
    TensorProduct.map D.equiv.toLinearMap D.compact.toBialgHom.toAlgHom.toLinearMap (Z.coact v) at hcoact
  calc
    _ = LinearMap.tensorComponent p.toLinearMap
        (TensorProduct.map D.equiv.toLinearMap D.compact.toBialgHom.toAlgHom.toLinearMap (Z.coact v)) :=
      congrArg (LinearMap.tensorComponent p.toLinearMap) hcoact
    _ = _ := LinearMap.tensorComponent_map p.toLinearMap D.equiv.toLinearMap
      D.compact.toBialgHom.toAlgHom.toLinearMap (Z.coact v)

/-- A fine compact evaluation, carried to the original coefficient,
intertwines the original compact Levi with its original inclusion. -/
theorem AssociatedFineCoefficient.originalEvaluation_equivariant
    {y : Fin n → ℝ}
    {hpart : ∀ a₁ a₂ : Ax, w y a₁ = w y a₂ ↔ w (originalFlag e g) a₁ = w (originalFlag e g) a₂}
    {Z : Representations.{0} (L (originalFlag e g))}
    (D : AssociatedFineCoefficient (n := n) (m := m) (R := R) (j := j) (b := b) e g y hpart Z)
    {U : Type} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)
    (f : U →ₗ[ℂ] D.inducing.V)
    (hf : ∀ p : (B y) →ₐ[ℂ] ℂ, ∀ u,
      f (RationalComodule.atPoint (p.comp (r y).toAlgHom) c u) =
        RationalComodule.atPoint p D.inducing.coaction (f u))
    (p : (B (originalFlag e g)) →ₐ[ℂ] ℂ) (u : U) :
    D.equiv.symm (f (RationalComodule.atPoint (p.comp (r (originalFlag e g)).toAlgHom) c u)) =
      RationalComodule.atPoint p Z.coaction (D.equiv.symm (f u)) := by
  let p' := p.comp D.compact.symm.toBialgHom.toAlgHom
  have hp : p'.comp D.compact.toBialgHom.toAlgHom = p := by
    apply AlgHom.ext
    intro a
    exact congrArg p (D.compact.symm_apply_apply a)
  have hr : p'.comp (r y).toAlgHom = p.comp (r (originalFlag e g)).toAlgHom := by
    apply AlgHom.ext
    intro a
    have ha := DFunLike.congr_fun D.restriction a
    change D.compact ((r (originalFlag e g)) a) = (r y) a at ha
    change p' ((r y) a) = p ((r (originalFlag e g)) a)
    exact (congrArg p' ha).symm.trans (DFunLike.congr_fun hp ((r (originalFlag e g)) a))
  calc
    _ = D.equiv.symm (f (RationalComodule.atPoint (p'.comp (r y).toAlgHom) c u)) :=
      congrArg (fun k ↦ D.equiv.symm (f (RationalComodule.atPoint k c u))) hr.symm
    _ = D.equiv.symm (RationalComodule.atPoint p' D.inducing.coaction (f u)) :=
      congrArg D.equiv.symm (hf p' u)
    _ = _ := by
      have h := congrArg D.equiv.symm
        (AssociatedFineCoefficient.atPoint e g D p' (D.equiv.symm (f u)))
      simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, hp] using h

end ClassicalFPP.SectionFour
