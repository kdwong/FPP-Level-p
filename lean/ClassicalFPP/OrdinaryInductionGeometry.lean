import ClassicalFPP.OrdinaryComparisonGeometry

/-! The actual real, Cartan and theta-stable parabolics in the SR--V setting. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "A" => ℂ ⊗[ℝ] A₀

/-- The genuine induction geometry. The compact coordinate kernels fix
the actual split element and compact grading scheme-theoretically, so no
connected component or finite character is omitted. All three parabolics
and their retractions are tied to their actual ambient Lie inclusions.
The split projection is the same Killing-orthogonal projection on both
ordinary parabolics. No representation-theoretic comparison is a field. -/
structure InductionGeometry (G : CartanGeometry Q D C alpha)
    (O T : Type u) [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T] where
  leviPair : GKCoordinates O G.levi
  cartanPair : GKCoordinates T G.cartan
  [leviPresentation : leviPair.Presentation]
  [cartanPresentation : cartanPair.Presentation]
  data : ComparisonData Q leviPair cartanPair G.splitSpace
  ordinaryGrading : G.cartan
  ordinaryGrading_real : ∃ Y : g₀, ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] Y
  ordinaryGrading_noncompact : G.thetaCartan ordinaryGrading = -ordinaryGrading
  ordinaryGrading_levi : elementCentralizer ordinaryGrading.val = G.levi
  ordinaryGrading_roots_real : ∀ beta : G.cartan.root, (beta.1 ordinaryGrading).im = 0
  outer_parabolic : data.outer.parabolicData.parabolic =
    nonnegativeRootSubalgebra G.cartan ordinaryGrading
  inner_parabolic : data.inner.parabolicData.parabolic =
    data.outer.parabolicData.parabolic.comap Q.l.incl
  cartan_parabolic : data.cartan.parabolic = Q.q.comap G.levi.incl
  levi_le_outer : G.levi ≤ data.outer.parabolicData.parabolic
  outer_retraction : ∀ X : G.levi,
    data.outer.parabolicData.projection (LieSubalgebra.inclusion levi_le_outer X) = X
  outer_kernel : ∀ X : data.outer.parabolicData.parabolic,
    data.outer.parabolicData.projection X = 0 ↔
      X.val ∈ positiveRootSubalgebra G.cartan ordinaryGrading
  innerCartanLift : G.cartan →ₗ⁅ℂ⁆ data.inner.parabolicData.parabolic
  innerCartanLift_include : ∀ H,
    (((innerCartanLift H : data.inner.parabolicData.parabolic) : Q.l) : g) = H.val
  innerCartanLift_retraction : ∀ H, data.inner.parabolicData.projection (innerCartanLift H) = H
  cartanLift : G.cartan →ₗ⁅ℂ⁆ data.cartan.parabolic
  cartanLift_include : ∀ H, (((cartanLift H : data.cartan.parabolic) : G.levi) : g) = H.val
  cartanLift_retraction : ∀ H, data.cartan.projection (cartanLift H) = H
  inner_outer_retractions : ∀ (X : data.inner.parabolicData.parabolic)
      (Y : data.outer.parabolicData.parabolic),
    (((X : data.inner.parabolicData.parabolic) : Q.l) : g) = Y.val →
      (data.inner.parabolicData.projection X : g) =
        (data.outer.parabolicData.projection Y : g)
  cartan_theta_retractions : ∀ (X : data.cartan.parabolic) (Y : Q.q),
    (((X : data.cartan.parabolic) : G.levi) : g) = Y.val →
      (data.cartan.projection X : g) = (Q.projection Y : g)
  levi_inclusion : G.levi.incl.comp leviPair.inclusion = data.outer.parabolicData.ambientPair.inclusion
  levi_adjoint : (G.levi.incl.toLinearMap.rTensor O).comp leviPair.adjoint.coact =
    data.outer.parabolicData.ambientPair.adjoint.coact.comp G.levi.incl.toLinearMap
  compact_outer_surjective : Function.Surjective data.outer.parabolicData.compact.coordinate
  compact_outer_kernel : RingHom.ker data.outer.parabolicData.compact.coordinate.toAlgHom.toRingHom =
    vectorFixingIdeal P.adjoint ((1 : ℂ) ⊗ₜ[ℝ] G.realSplit)
  compact_cartan_surjective : Function.Surjective data.cartan.compact.coordinate
  compact_maps : data.inner.parabolicData.compact.coordinate.comp Q.restriction =
    data.cartan.compact.coordinate.comp data.outer.parabolicData.compact.coordinate
  compact_cartan_kernel :
    RingHom.ker (data.cartan.compact.coordinate.comp
      data.outer.parabolicData.compact.coordinate).toAlgHom.toRingHom =
      vectorFixingIdeal P.adjoint ((1 : ℂ) ⊗ₜ[ℝ] G.realSplit) ⊔
        vectorFixingIdeal P.adjoint (Q.grading : g)
  cartan_adjoint_trivial : ∀ H : G.cartan, cartanPair.adjoint.coact H = H ⊗ₜ[ℂ] (1 : T)
  cartan_inclusion : G.cartan.incl.comp cartanPair.inclusion = P.inclusion.comp
    (data.outer.parabolicData.compact.tangent.comp data.cartan.compact.tangent)
  cartan_adjoint : (G.cartan.incl.toLinearMap.rTensor T).comp cartanPair.adjoint.coact =
    (corestrictRationalComodule (data.cartan.compact.coordinate.comp
      data.outer.parabolicData.compact.coordinate).toCoalgHom P.adjoint).coact.comp
        G.cartan.incl.toLinearMap
  splitProjection : g →ₗ[ℂ] G.splitSpace
  splitProjection_cartan : ∀ H : G.cartan,
    (splitProjection H.val).val = (1 / 2 : ℂ) • (H - G.thetaCartan H)
  splitProjection_orthogonal : ∀ X : g, ∀ Y : G.splitSpace,
    killingForm ℂ g X (G.splitInclusion Y) =
      killingForm ℂ g (G.splitInclusion (splitProjection X)) (G.splitInclusion Y)
  inner_split : ∀ X : data.inner.parabolicData.parabolic,
    data.innerSplit.projection X = splitProjection (((X : data.inner.parabolicData.parabolic) : Q.l) : g)
  outer_split : ∀ X : data.outer.parabolicData.parabolic,
    data.outerSplit.projection X = splitProjection X.val

namespace InductionGeometry

attribute [instance] leviPresentation cartanPresentation

variable {G : CartanGeometry Q D C alpha} (I : InductionGeometry G O T)

/-- The actual restriction from the original compact group to the
common compact Cartan, including its finite components. -/
def cartanRestriction : A →ₐc[ℂ] T :=
  I.data.cartan.compact.coordinate.comp I.data.outer.parabolicData.compact.coordinate

/-- Half the trace on the actual compact-Cartan nilradical inside MA. -/
def rhoM : Module.Dual ℂ G.cartan :=
  (1 / 2 : ℂ) • (LinearMap.trace ℂ I.data.cartan.radical.V).comp
    (I.data.cartan.radical.action.toLinearMap.comp I.cartanLift.toLinearMap)

/-- The closed Langlands chamber for the chosen actual real parabolic.
The projected ambient coroots give its restricted-root inequalities. -/
def IsDominant (ν : Module.Dual ℂ G.splitSpace) : Prop :=
  ∀ beta : G.cartan.root, 0 < (beta.1 I.ordinaryGrading).re →
    0 ≤ (ν (I.splitProjection ((IsKilling.rootSystem G.cartan).coroot beta : g))).re

end InductionGeometry
end ClassicalFPP.OrdinaryInduction.SRV
