import AlgebraicFPP.ParabolicData
import ClassicalFPP.ProjectedParameterParabolic

/-! Passage to a different compact group with the same Cartan involution. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open RationalComodule
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {A A' B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing A'] [HopfAlgebra ℝ A'] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (P' : CartanPair A' g)
  (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => (Q.grading : 𝔤)
local notation "U" => compactGradingStabilizer P' H
local notation "ρ" => rationalStabilizerRestriction P'.adjoint H

private def stabilizerPair : GKCoordinates U 𝔤 where
  inclusion := P'.inclusion.comp (coordinateTangentMap ρ)
  adjoint := letI := P'.adjoint; Corestrict (M := 𝔤) (ρ).toCoalgHom

local notation "K" => stabilizerPair P' Q

private def stabilizerMap : GKCoordinates.CompactRestriction P'.pairCoordinates K where
  coordinate := ρ
  tangent := coordinateTangentMap ρ
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional ρ D).symm
  adjoint_eq := rfl

private theorem fixes : (K).adjoint.coact H = H ⊗ₜ[ℂ] (1 : U) :=
  rationalStabilizerRestriction_fixes P'.adjoint H

private local instance : Module.Flat ℂ U := by
  let : Module.Free ℂ U := Module.Free.of_divisionRing ℂ _
  exact Module.Flat.of_free

private theorem q_eq : Q.q = nonnegativeRootSubalgebra Q.C.h Q.grading := by
  apply LieSubalgebra.toSubmodule_injective
  exact Q.parabolic_space.trans (nonnegativeRootSubalgebra_root_space Q.C.h Q.grading).symm

private theorem l_eq : Q.l = zeroRealRootSubalgebra Q.C.h Q.grading := by
  apply LieSubalgebra.toSubmodule_injective
  exact Q.levi_space.trans (zeroRealRootSubalgebra_root_space Q.C.h Q.grading).symm

private def qComodule : letI := (K).adjoint; TauCeti.Subcomodule ℂ U 𝔤 :=
  fixedCartanRootSubcomodule (stabilizerMap P' Q) Q.C.h Q.grading (fixes P' Q)
    Q.q {z | 0 ≤ z.re} (by
      rw [q_eq Q]
      simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq])

private def lComodule : letI := (K).adjoint; TauCeti.Subcomodule ℂ U 𝔤 :=
  fixedCartanRootSubcomodule (stabilizerMap P' Q) Q.C.h Q.grading (fixes P' Q)
    Q.l {z | z.re = 0} (by
      rw [l_eq Q]
      exact zeroRealRootSubalgebra_toSubmodule Q.C.h Q.grading)

private def uComodule : letI := (K).adjoint; TauCeti.Subcomodule ℂ U 𝔤 :=
  fixedCartanRootSubcomodule (stabilizerMap P' Q) Q.C.h Q.grading (fixes P' Q)
    Q.u {z | 0 < z.re} (by
      simp only [ProperThetaStableParabolic.u, positiveRootSubalgebra,
        LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq])

private def lPair : GKCoordinates U Q.l where
  inclusion :=
    { toFun D := ⟨(K).inclusion D, by
        rw [l_eq Q]
        exact fixedCartan_inclusion_mem_zeroRealRoot (stabilizerMap P' Q) Q.C.h Q.grading
          (fixes P' Q) D⟩
      map_add' D E := Subtype.ext ((K).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((K).inclusion.map_smul z D)
      map_lie' := fun {D E} ↦ Subtype.ext ((K).inclusion.map_lie D E) }
  adjoint := letI := (K).adjoint; (lComodule P' Q).instComodule

private def qPair : GKCoordinates U Q.q where
  inclusion := (LieSubalgebra.inclusion Q.levi_le_parabolic).comp (lPair P' Q).inclusion
  adjoint := letI := (K).adjoint; (qComodule P' Q).instComodule

/-- Keep the original Lie parabolic, Levi projection and grading. The new
compact Levi is the stabilizer of the same element in the new compact group. -/
def changeCompactGroup (e : P'.theta = P.theta) : ProperThetaStableParabolic P' U where
  C := Q.C
  grading := Q.grading
  imaginary_compact := by
    obtain ⟨T,hT⟩ := Q.imaginary_compact
    refine ⟨⟨T.val, ?_⟩, hT⟩
    unfold CartanPair.kReal
    rw [e]
    exact T.property
  grading_real := Q.grading_real
  adapted := Q.adapted
  q := Q.q
  l := Q.l
  parabolic_space := Q.parabolic_space
  levi_space := Q.levi_space
  proper := Q.proper
  theta_stable := by rw [e]; exact Q.theta_stable
  cartan_le_levi := Q.cartan_le_levi
  levi_le_parabolic := Q.levi_le_parabolic
  projection := Q.projection
  projection_levis := Q.projection_levis
  projection_kernel := Q.projection_kernel
  restriction := ρ
  restriction_surjective := rationalStabilizerRestriction_surjective P'.adjoint H
  restriction_kernel := rationalStabilizerRestriction_kernel P'.adjoint H
  compactInclusion := coordinateTangentMap ρ
  compact_differential := coordinateTangentMap_functional ρ
  ambientPair := K
  parabolicPair := qPair P' Q
  leviPair := lPair P' Q
  ambient_inclusion := rfl
  ambient_adjoint := rfl
  parabolic_inclusion := rfl
  levi_inclusion := rfl
  parabolic_adjoint := letI := (K).adjoint; (qComodule P' Q).subtype.map_coact
  levi_adjoint := letI := (K).adjoint; (lComodule P' Q).subtype.map_coact
  radicalCoaction := letI := (K).adjoint; (uComodule P' Q).instComodule
  radical_adjoint := letI := (K).adjoint; (uComodule P' Q).subtype.map_coact
  radicalAction := Q.radicalAction
  radical_lie := Q.radical_lie

theorem parabolicData_changeCompactGroup (e : P'.theta = P.theta) :
    parabolicData (changeCompactGroup P' Q e) = parabolicData Q := by
  have hk : P'.k = P.k := by unfold CartanPair.k CartanPair.kReal; rw [e]
  have hd : (changeCompactGroup P' Q e).degree = Q.degree := by
    change Module.finrank ℂ (Q.u ⊓ P'.k : LieSubalgebra ℂ 𝔤) = _
    rw [hk]
    rfl
  unfold parabolicData
  rw [hd]
  rfl

end ClassicalFPP.ABPTV
