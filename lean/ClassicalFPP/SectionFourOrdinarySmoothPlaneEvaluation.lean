import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourOrdinarySmoothSections

/-! Compact evaluation for the projective tensor realization. -/

noncomputable section
open Langlands.HarishChandra

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s) (mu : Fin n → ℤ)
  (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of A)
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)
local notation "Kᵣ" => (pt ⟶ (KG).X)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => centralOrdinaryCompactRealInclusion hs
local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Cᵣ" => WithConv (O₀ →ₐ[ℝ] ℝ)
local notation "ε" => CompactRealPoints.pointHom A
local notation "ξ" => complexPointHom O₀
local notation "P₀" => originalSymplecticCartanPair n
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "G₀" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] O₀
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu

open scoped SmoothSectionInstances

variable {r : centralSplitFunctions s hs} (F : SplitFlagSmoothScheme r.val)
local notation "PG" => (F.parabolic : Grp (Over Base))
local notation "p₀" => F.originalRealParabolicInclusion hs

private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- Restriction of the coefficient to the compact intersection may be
identified with a given compact action before applying the section theorem. -/
private theorem compactEquiv_of_restriction
    (J : OrdinaryInduction.SRV.InductionGeometry (G₀) (O) (T))
    (hJ : (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).SameCompactRestrictions J)
    (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ (G₀).splitSpace)
    (j₀ : Cᵣ →* (pt ⟶ (PG).X)) (hcomm : ∀ z, p₀ (j₀ z) = k₀ (i₀ z))
    (hC : ∀ (a : pt ⟶ (PG).X) (u : Kᵣ), p₀ a = k₀ u → ∃ z, j₀ z = a ∧ i₀ z = u)
    (σ : Representation ℂ (pt ⟶ (PG).X) V)
    (ρ : Representation ℂ Cᵣ V) (hρ : σ.comp j₀ = ρ)
    (hσ : ∀ v ∈ kFiniteVectors ρ, ContMDiff (Chart PG) 𝓘(ℝ, V) ∞ (fun a ↦ σ a v))
    (a : IntertwiningMap ((pointRepresentation Z.coaction).comp ξ) ρ)
    (ha : Function.Injective a) (hfin : ∀ w ∈ kFiniteVectors ρ, ∃ z, a z = w) :
    CartanPair.HasNormalizedSectionEquivalence (IG := Chart SpG) (K := points ℝ XK ℝ)
      (P₀) J.leviPair J.data.outer (J.data.outerSplit.character ν) Z ε p₀ k₀ σ a.toLinearMap := by
  proof_checkpoint "plane compact: restriction data"
  subst ρ
  exact centralOrdinary_exists_actualSmoothCompactEquiv hs hpos mu hmu hlen hform F J hJ Z ν
    j₀ hcomm hC σ hσ a ha hfin

section Projective

open OrdinaryInduction RealPlane

local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "Iplanes" => LinearLeviPlaneIndices Fib
local notation "L" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n

/-- The normalized smooth induction from the prescribed real planes and
lines has the ordinary compact module and its prescribed evaluation.
The parabolic and its compact intersection are independent of the
continuous inducing parameter. -/
theorem centralOrdinary_exists_projectiveSmoothCompactEquiv
    (J : SRV.InductionGeometry (G₀) (O) (T))
    (hJ : (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).SameCompactRestrictions J)
    (hr : J.ordinaryGrading.val = (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs r)
    (Z : Representations.{0} J.leviPair)
    (plane : Iplanes → (G₀).levi →ₗ⁅ℂ⁆ planeLie)
    (S : Finset (centralOrdinaryLineIndices (n := n) s))
    (R : DiscretePlaneTensorRealization Z (fun _ ↦ 2) plane (L).compact (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (G₀).splitSpace) :
    let σ := centralOrdinarySchemeProjectiveAction hs hpos mu hmu hlen hform J r hr F S ν
    let a := centralOrdinaryProjectiveCompactIntertwiner hs hpos mu hmu hlen hform S R
    CartanPair.HasNormalizedSectionEquivalence (IG := Chart SpG) (K := points ℝ XK ℝ)
      (P₀) J.leviPair J.data.outer (J.data.outerSplit.character ν) Z ε p₀ k₀ σ a.toLinearMap := by
  intro σ a
  proof_checkpoint "plane compact: section data"
  obtain ⟨j₀, hcomm, hC⟩ :=
    F.exists_originalOrdinaryCompactIntersection hs hpos mu hmu hlen hform J r hr
  let ρ := centralOrdinaryProjectiveCompactAction hs hpos mu hmu hlen hform S
  have hρ : σ.comp j₀ = ρ := by
    apply MonoidHom.ext
    intro z
    have hp : (F.originalParabolicRealEquiv hs (j₀ z)).val.val =
        centralOriginalOrdinaryCompactPointMatrix s hs ℝ z.ofConv := by
      rw [← F.originalRealParabolicInclusion_matrix hs, hcomm,
        centralOrdinaryCompactRealInclusion_matrix hs]
    have hν := centralOrdinarySchemeNormalizedCharacter_eq_one_at_compact hs hpos mu hmu hlen hform
      r F ν (j₀ z) (i₀ z) (hcomm z)
    change (centralOrdinarySchemeNormalizedCharacter hs hpos mu hmu hlen hform r F ν (j₀ z) : ℂ) •
      centralOrdinaryFlagProjectiveAction hs hpos mu hmu hlen hform J r hr S
        (F.originalParabolicRealEquiv hs (j₀ z)) = ρ z
    rw [hν, Units.val_one, one_smul]
    exact centralOrdinaryFlagProjectiveAction_compact hs hpos mu hmu hlen hform S J r hr _ z hp
  proof_checkpoint "plane compact: character"
  have hσ (v : planeProductFunctions Iplanes) (hv : v ∈ kFiniteVectors ρ) :
      ContMDiff (Chart PG) 𝓘(ℝ, planeProductFunctions Iplanes) ∞ (fun p ↦ σ p v) := by
    have hv' := (centralOrdinaryProjectiveCompactFinite hs hpos mu hmu hlen hform S v).mp hv
    rw [planeProductCompactFinite_eq_span] at hv'
    exact centralOrdinarySchemeProjectiveAction_orbit_smooth hs hpos mu hmu hlen hform J r hr F S ν v hv'
  proof_checkpoint "plane compact: smoothness"
  have hlin := centralOrdinaryProjectiveCompactIntertwiner_range hs hpos mu hmu hlen hform S R
  proof_checkpoint "plane compact: range"
  have he := compactEquiv_of_restriction hs hpos mu hmu hlen hform F
    (V := planeProductFunctions Iplanes) J hJ Z ν j₀ hcomm hC σ
    (centralOrdinaryProjectiveCompactAction hs hpos mu hmu hlen hform S) hρ hσ a hlin.1 hlin.2
  proof_checkpoint "plane compact: extension"
  checked_auxiliary => exact he

end Projective

end ClassicalFPP.SectionFour
