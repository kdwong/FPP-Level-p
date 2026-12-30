import AlgebraicFPP.Symplectic.FixedTangent
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.Symplectic.RealStabilizer
import AlgebraicFPP.SphericalStabilizerIntegral
import SharedGK.Modules.Subpairs
import ClassicalFPP.SectionFiveQuaternionicOrdinaryParabolic
import ClassicalFPP.SplitAdjointCompactIntersection
import ClassicalFPP.SectionFiveQuaternionicLieCentralizer
import ClassicalFPP.RestrictedAdjointModule
import ClassicalFPP.RationalFixedLieAction
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-! The actual compact stabilizer and rational ordinary parabolic pair. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" => quaternionicResidualSplitElement s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] S
local notation "q" => quaternionicResidualOrdinaryParabolic s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The coordinate algebra of the actual compact centralizer of the
ordinary split element in the original compact quaternionic product. -/
abbrev quaternionicResidualOrdinaryCompactCoordinates : CommHopfAlgCat ℂ :=
  quaternionicLieCentralizerCoordinateAlgebra (s + m) s H

local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : Module.Flat ℂ B := by
  letI : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  exact Module.Flat.of_free

local notation "K" => quaternionicLieCentralizerAmbientPair (s + m) s H
local notation "r" => quaternionicLieCentralizerRestrictionPair (s + m) s H
local notation "hH" => quaternionicLieCentralizerAmbientPair_fixes (s + m) s H

open ABPTV

/-- The real split element has a compact real stabilizer. -/
instance (priority := 100) quaternionicResidualOrdinaryCompactPresentation :
    (K).Presentation := by
  let π := (quaternionicLieCentralizerRestriction (s + m) s H).hom
  have hs : Function.Surjective π := quaternionicLieCentralizerRestriction_surjective _ _ _
  letI := quaternionicCompactProductCoordinate_finiteType (p := s + m) («q» := s)
  letI : Algebra.FiniteType ℂ B := Algebra.FiniteType.of_surjective π.toAlgHom hs
  have hc := CompactMultiplicity.real_stabilizer_kernel
    (originalQuaternionicSymplecticCartanPair_real (s + m) s) S π
    (quaternionicLieCentralizerRestriction_kernel (s + m) s H)
  let γ := CoordinateConjugation.complexification
    (quaternionicCompactProductCoordinateAlgebra (s + m) s)
  exact compactRestrictionPresentation («P» := P) (r) hs
    ((quaternionicProductRealization (s + m) s).subgroup_reductive
      (CompactRealization.quotient_points π hs) (γ.quotient π hs hc)
      π hs (γ.quotient_apply π hs hc))

/-- The original adjoint representation restricted to the full compact
split-element centralizer. -/
abbrev quaternionicResidualOrdinaryAdjointModule : Representations K :=
  Representations.restrictedAdjoint (P).pairCoordinates K r
    (P).preservesBracket (P).adjoint_differential

/-- On the original compact algebra, the ordinary parabolic is exactly
the centralizer of its split element. -/
theorem quaternionicResidualOrdinaryParabolic_compact_iff (x : G) (hx : x ∈ (P).k) :
    x ∈ q ↔ ⁅H, x⁆ = 0 := by
  have hS : (P).theta S = -S := quaternionicResidualSplitElement_theta s m d
  have ht : complexificationLieEquiv (P).theta H = -H := by
    rw [complexificationLieEquiv_tmul, hS, TensorProduct.tmul_neg]
  exact nonnegativeAdjoint_fixed_iff_commutes _ H ht x ((P).complexificationTheta_fixed hx)

/-- The tangent algebra of the actual compact stabilizer centralizes
the original ordinary split element. -/
theorem quaternionicResidualOrdinaryCompact_inclusion_commutes
    (D : AlgebraicGroupLieAlgebra ℂ B) : ⁅H, (K).inclusion D⁆ = 0 :=
  ABPTV.compactRestriction_commutes («P» := P) (r) H hH D

private theorem ordinaryCompact_inclusion_mem (D : AlgebraicGroupLieAlgebra ℂ B) :
    (K).inclusion D ∈ q := by
  apply Submodule.mem_iSup_of_mem ⟨0, le_refl 0⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H, (K).inclusion D⁆ = (0 : ℂ) • (K).inclusion D
  exact (quaternionicResidualOrdinaryCompact_inclusion_commutes s m d D).trans
    (zero_smul ℂ ((K).inclusion D)).symm

/-- The original rational adjoint action on the actual ordinary parabolic. -/
def quaternionicResidualOrdinaryParabolicSubcomodule :
    letI := (K).adjoint
    TauCeti.Subcomodule ℂ B G := by
  letI := (K).adjoint
  have hb := ABPTV.compactRestriction_bracket («P» := P) (r)
  let U := ⨆ a : {a : ℝ // 0 ≤ a},
    fixedAdjointEigenspace (K).adjoint hb H hH (a.val : ℂ)
  have hU : U.toSubmodule = (q).toSubmodule := by
    simp only [U, TauCeti.Subcomodule.iSup_toSubmodule, fixedAdjointEigenspace_toSubmodule] <;> rfl
  refine TauCeti.Subcomodule.ofSubmodule (q).toSubmodule ?_
  rw [← hU]
  exact fun _ hx ↦ U.coact_mem hx

/-- The ordinary parabolic with the full actual rational compact stabilizer. -/
def quaternionicResidualOrdinaryParabolicPair : GKCoordinates B q where
  inclusion :=
    { toFun D := ⟨(K).inclusion D, ordinaryCompact_inclusion_mem s m d D⟩
      map_add' D E := Subtype.ext ((K).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((K).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((K).inclusion.map_lie D E) }
  adjoint := letI := (K).adjoint
    (quaternionicResidualOrdinaryParabolicSubcomodule s m d).instComodule

theorem quaternionicResidualOrdinaryParabolicPair_inclusion :
    (q).incl.comp (quaternionicResidualOrdinaryParabolicPair s m d).inclusion =
      (K).inclusion := rfl

theorem quaternionicResidualOrdinaryParabolicPair_adjoint :
    ((q).incl.toLinearMap.rTensor B).comp
      (quaternionicResidualOrdinaryParabolicPair s m d).adjoint.coact =
        (K).adjoint.coact.comp (q).incl.toLinearMap :=
  letI := (K).adjoint
  (quaternionicResidualOrdinaryParabolicSubcomodule s m d).subtype.map_coact

instance (priority := 100) quaternionicResidualOrdinaryParabolicPresentation :
    (quaternionicResidualOrdinaryParabolicPair s m d).Presentation :=
  GKCoordinates.Presentation.subalgebra («P» := K)
    (quaternionicResidualOrdinaryCompactPresentation s m d)
    (quaternionicResidualOrdinaryParabolicPair s m d)
    (quaternionicResidualOrdinaryParabolicPair_inclusion s m d)
    (quaternionicResidualOrdinaryParabolicPair_adjoint s m d)

end ClassicalFPP.SectionFive
