import SharedGK.Modules.Basic
import SharedGK.FullParabolic.FullLeft
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Vanishing in positive degrees when the compact group is unchanged. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Langlands.HarishChandra

namespace Langlands.HarishChandra

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (X : C) (n : ℕ)

/-- Exact functors have no higher right derived functors. -/
theorem rightDerived_isZero [EnoughInjectives C] :
    IsZero ((F.rightDerived (n + 1)).obj X) := by
  let I := InjectiveResolution.of X
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F (n + 1))
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.Exact.map (I.cocomplex_exactAt_succ n) F

/-- Exact functors have no higher left derived functors. -/
theorem leftDerived_isZero [EnoughProjectives C] :
    IsZero ((F.leftDerived (n + 1)).obj X) := by
  let P := ProjectiveResolution.of X
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj F (n + 1))
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.Exact.map (P.complex_exactAt_succ n) F

end Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g] (H : HarishChandraPair K g)

local notation "R" => CompactMap.identity H

/-- For the identity compact homomorphism the ordinary Zuckerman functor
is naturally isomorphic to the identity. -/
def ordinaryZuckermanIso : (R).zuckerman ≅ 𝟭 (GK.{0} H) := by
  letI := (R).zuckermanAdjunction.isRightAdjoint
  exact (R).zuckerman.rightDerivedZeroIsoSelf.symm ≪≫ zuckermanIso H

theorem rightZuckerman_succ (X : GK.{0} H) (n : ℕ) :
    IsZero (((R).rightZuckerman (n + 1)).obj X) := by
  letI := Functor.isEquivalence_of_iso (ordinaryZuckermanIso H).symm
  exact rightDerived_isZero (R).zuckerman X n

theorem leftBernstein_succ (X : GK.{0} H) (n : ℕ) :
    IsZero (((R).leftBernstein (n + 1)).obj X) := by
  letI := Functor.isEquivalence_of_iso (bernsteinIso H).symm
  exact leftDerived_isZero (R).bernstein X n

variable {U V W : LieSubalgebra ℂ g} {h : H.Stable U} {l : H.Stable V} {w : H.Stable W}

/-- This applies to any stable projection with unchanged compact group,
including a proper parabolic containing the compact Lie algebra. -/
theorem rightInduction_succ (p : h.Projection l) (Z : GK.{0} l.pair) (n : ℕ) :
    IsZero (((R).rightCohomologicalInduction p (n + 1)).obj Z) :=
  rightZuckerman_succ H (p.normalizedCoinduction.obj Z) n

theorem leftInduction_succ {p : h.Projection l} {q : w.Projection l}
    (o : Opposed p q) (Z : GK.{0} l.pair) (n : ℕ) :
    IsZero (((R).leftCohomologicalInduction o (n + 1)).obj Z) :=
  leftBernstein_succ H (o.normalizedInduction.obj Z) n

end Langlands.RealCoveringGroups.HarishChandraPair.FullParabolic
