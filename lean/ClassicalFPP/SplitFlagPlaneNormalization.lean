import ClassicalFPP.SplitRelativeFlag
import ClassicalFPP.SectionFourCentralOrdinaryPlaneIsotropic
import ClassicalFPP.SectionFourZeroSignWallCircle

/-! A compact rotation on the active plane of a three-dimensional
linear block. All matrix conditions are in the ambient defining
representation, independently of a presentation of the Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates

variable {d d' c : Fin n → ℝ} {J : Type} [DecidableEq J]

/-- A plane and a line coalesce away from zero. The labels identify
the actual simultaneous eigenspaces in the defining representation.
Only the indicated exchange and its negative occur in this Levi. -/
structure ThreeSpaceExchange {b : ℕ} (d d' c : Fin n → ℝ) (label : Fin n → Fin b)
    (p q : Ax) (k : Fin b) : Prop where
  blocks : ∀ i j, w d i = w d j ↔ Sum.map label label i = Sum.map label label j
  before : w d p < w d q
  after : w d' q < w d' p
  nonzero : w c p ≠ 0
  coalesce : ∀ i, w c i = w c p ↔ Sum.map label label i = Sum.map label label p ∨
    Sum.map label label i = Sum.map label label q
  dimension : Fintype.card (lemma47SplitFibre c (w c p)) = 3
  changes : let a := Sum.map label label
    ∀ i j, w c i = w c j → w d i < w d j →
      (a i = a p ∧ a j = a q) ∨
      (a i = oppositeSignedSplitAxis (a q) ∧ a j = oppositeSignedSplitAxis (a p))
  active : Sum.elim id id (Sum.map label label p) = k ∨
    Sum.elim id id (Sum.map label label q) = k

/-- The block of a compact point on a specified unsigned axis. -/
def splitPointBlock (label : Fin n → J) (t : A₀ →ₐ[ℂ] ℂ) (k : J) :
    Matrix {i // label i = k} {i // label i = k} ℂ :=
  ((compactComplexDefiningMatrix n).map t).submatrix
    (fun i ↦ Sum.inl i.val) (fun i ↦ Sum.inl i.val)

/-- A point with isotropic eigenvalues 2 and 1/2 on one plane and
identity on every other block. The choice of ordered orthogonal
coordinates is immaterial. -/
structure SinglePlaneRotation (label : Fin n → J) (k : J) (t : A₀ →ₐ[ℂ] ℂ) : Prop where
  plane : ∃ e : Fin 2 ≃ {i // label i = k},
    RealPlane.planeIsotropicChangeInverse * (splitPointBlock label t k).submatrix e e *
      RealPlane.planeIsotropicChange =
      RealPlane.planeOrthogonalGenericMatrix.map
        (RealPlane.planeOrthogonalDiagonalPoint (Units.mk0 2 (by norm_num)))
  other : ∀ j, j ≠ k → splitPointBlock label t j = 1

/-- A module for the relative compact group of circle degrees bounded
by two contributes only at the first possible degree of a discrete
plane. The scalar on that isotypic component is normalized to one. -/
def NormalizedOnThreeSpace {W : Type} [AddCommGroup W] [Module ℂ W]
    {D : SplitFibre d} {D' : SplitFibre d'}
    (R : SplitStage D c) (S : SplitStage D' c)
    (j : D.module.V ≃ₗ[ℂ] W) (j' : D'.module.V ≃ₗ[ℂ] W)
    (T : R.standard ⟶ S.standard) : Prop :=
  ∀ {b : ℕ} (label : Fin n → Fin b) (p q : Ax) (k : Fin b),
    ThreeSpaceExchange d d' c label p q k →
    ∀ (y : D.C →ₐ[ℂ] ℂ), SinglePlaneRotation label k (y.comp D.compact.toAlgHom) →
      let x := y.comp R.data.parabolicData.compact.coordinate.toAlgHom
      ∀ {m : ℕ} (U : TauCeti.Comodule ℂ (B c) (Fin m → ℂ)),
        Submodule.span ℂ {u | ∃ z : ℤ, |z| ≤ 2 ∧ atPoint x U u = (2 : ℂ) ^ z • u} = ⊤ →
          letI := U
          letI := R.standard.coaction
          ∀ (f : TauCeti.Comodule.Hom ℂ (B c) (Fin m → ℂ) R.standard.V) u,
            j' (S.evaluation (Representations.linearMap T (f u))) = j (R.evaluation (f u))

end ClassicalFPP.SectionFour
