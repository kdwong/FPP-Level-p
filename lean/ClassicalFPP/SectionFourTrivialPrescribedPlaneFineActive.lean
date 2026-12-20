import ClassicalFPP.SectionFourTrivialPrescribedPlaneFineSection
import Mathlib.RingTheory.HopfAlgebra.Convolution
import ClassicalFPP.SectionFourTrivialPrescribedPlaneLineStages
import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes
import ClassicalFPP.SectionFourTrivialPlaneFinePointEquivariance
import ClassicalFPP.SectionFourLemma47CompactPointProductEquiv
import ClassicalFPP.SectionFourLemma47PlaneInducingWeight

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule WithConv Representation Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Matrix TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n m R j b : ℕ}
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "B" x => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "O₂" => WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n) (d : Lemma47SplitBlock R j b → ℝ) (hd : ∀ p, 0 < d p)
    (he : Function.Injective d) (p : Fin R) (q : Fin b)

local notation "x" => lemma47SplitAxis I e d
local notation "K₀" => WithConv ((B x) →ₐ[ℂ] ℂ)
local notation "P" => lemma47SplitCompactPointProductEquiv e d hd he
local notation "f" => prescribedPlaneLineFrame e p q
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points
local notation "OtherFactors" => ((Fin j ⊕ Fin b) → rootsOfUnity 2 ℂ) ×
  WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m) →ₐ[ℂ] ℂ)

local notation "planeSection" => prescribedPlaneFineSection e d hd he p
local notation "planeProjection" => prescribedPlaneFineProjection e d hd he p

theorem prescribedPlaneFinePoint_restriction
    {A B₁ C : Type} [CommRing A] [Bialgebra ℂ A]
    [CommRing B₁] [Bialgebra ℂ B₁] [CommRing C] [Bialgebra ℂ C]
    (a : A →ₐc[ℂ] B₁) (b : B₁ →ₐc[ℂ] C) (c : A →ₐc[ℂ] C) (hc : b.comp a = c)
    (z : WithConv (C →ₐ[ℂ] ℂ)) :
    BialgHom.mapDomain a (BialgHom.mapDomain b z) = BialgHom.mapDomain c z := by
  subst c
  rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2600 in
/-- The original fine active point is the orthogonal plane matrix
and the sign on the moving line. -/
theorem prescribedPlaneFineActiveMatrix
    (y : Fin n → ℝ) (sgn : Bool) (r : (B y) →ₐc[ℂ] (B x))
    (hr : r.comp (lemma47SplitCompactComplexRestriction y) = lemma47SplitCompactComplexRestriction x)
    (g : K₀) :
    let H := planeIsotropicChange * (planeOrthogonalGenericMatrix.map (planeProjection g).ofConv) *
      planeIsotropicChangeInverse
    let χ := ((P g).2.1 (.inr q)).val.val
    planeWallActiveMatrix f y (prescribedPlaneLineSign e p sgn) (BialgHom.mapDomain r g) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H 0 0
        (Matrix.diagonal fun _ : Fin 1 ↦ χ)) := by
  intro H χ
  have hnat : BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y)
      (BialgHom.mapDomain r g) = BialgHom.mapDomain (lemma47SplitCompactComplexRestriction x) g := by
    exact prescribedPlaneFinePoint_restriction (lemma47SplitCompactComplexRestriction y) r
      (lemma47SplitCompactComplexRestriction x) hr g
  unfold planeWallActiveMatrix
  rw [hnat, map_mul, map_mul]
  simp only [Units.val_mul]
  rw [wallSignCompactPoint_native (prescribedPlaneLineSign e p sgn),
    wallSignCompactPoint_inv_native (prescribedPlaneLineSign e p sgn)]
  let factors := P g
  have hProjection : planeProjection g = factors.1 p := rfl
  let signs (i : Fin j ⊕ Fin b) := (factors.2.1 i).val.val
  have hsigns (i : Fin j ⊕ Fin b) : signs i ^ 2 = 1 :=
    (mem_rootsOfUnity' 2 (factors.2.1 i).val).mp (factors.2.1 i).property
  let planes (i : Fin R) := (factors.1 i).ofConv
  let probe := lemma47SplitCompactProductPoint e d hd he
    factors.2.2.ofConv planes signs hsigns
  have hprobe : (toConv probe : K₀) = g :=
    (lemma47SplitCompactPointProductEquiv_symm_apply e d hd he factors).symm.trans
      ((P).symm_apply_apply g)
  have hdata : lemma47SplitCompactBlockPointsEquiv I e d hd he g.ofConv =
      lemma47CompactProductPointData factors.2.2.ofConv planes signs hsigns :=
    (congrArg (fun z : K₀ ↦ lemma47SplitCompactBlockPointsEquiv I e d hd he z.ofConv)
      hprobe.symm).trans
      (lemma47SplitCompactProductPoint_data e d hd he factors.2.2.ofConv planes signs hsigns)
  have hphase := lemma47SplitCompact_nativePhaseMatrix I e d hd he g.ofConv
  rw [hdata] at hphase
  have hphaseEntry (i j : Fin m ⊕ Sigma I) := congrFun (congrFun hphase i) j
  simp only [Matrix.submatrix_apply] at hphaseEntry
  have hH : H = planeIsotropicChange * (planeOrthogonalGenericMatrix.map (planes p)) *
      planeIsotropicChangeInverse := by
    change planeIsotropicChange * (planeOrthogonalGenericMatrix.map (planeProjection g).ofConv) *
      planeIsotropicChangeInverse = _
    rw [hProjection] <;> rfl
  have hχ : χ = signs (.inr q) := rfl
  have hlast : (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm (2 : Fin 3) = Sum.inr 0 :=
    finSumFinEquiv_symm_last (n := 2)
  apply Matrix.ext
  intro u v
  induction u using Fin.lastCases <;> induction v using Fin.lastCases
  all_goals
    simp [hH,hχ,hlast,Matrix.submatrix_apply,Matrix.reindex_apply,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply,
      prescribedPlaneLineSign_plane,prescribedPlaneLineSign_line,
      prescribedPlaneLineFrame_plane,prescribedPlaneLineFrame_line,
      lemma47CompactProductPointData_plane,lemma47CompactProductPointData_line,
      Matrix.blockDiagonal'_apply,hphaseEntry,Complex.I_sq]
  all_goals
    cases sgn <;> (try simp [prescribedPlaneLineSign, hlast, Complex.I_sq]) <;>
      ring_nf <;> simp [Complex.I_sq]

end ClassicalFPP.SectionFour
