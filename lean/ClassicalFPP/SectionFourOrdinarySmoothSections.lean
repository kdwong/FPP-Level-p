import SharedGK.Modules.Basic
import ClassicalFPP.OrdinarySmoothSectionEquivalence
import ClassicalFPP.SectionFourOrdinarySmoothCharts

/-! Extension of the compact evaluation equivalence to smooth sections. -/

noncomputable section
open Langlands.HarishChandra

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000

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

/-- An identification of the finite inducing vectors with the specified
ordinary coefficient gives the compact equivalence between ordinary
induction and genuine smooth induction, with its literal evaluation on
all compact translates. -/
theorem centralOrdinary_exists_actualSmoothCompactEquiv
    (J : OrdinaryInduction.SRV.InductionGeometry (G₀) (O) (T))
    (hJ : (centralOriginalInductionGeometry s hs hpos mu hmu hlen hform).SameCompactRestrictions J)
    (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ (G₀).splitSpace)
    (j₀ : Cᵣ →* (pt ⟶ (PG).X)) (hcomm : ∀ z, p₀ (j₀ z) = k₀ (i₀ z))
    (hC : ∀ (a : pt ⟶ (PG).X) (u : Kᵣ), p₀ a = k₀ u → ∃ z, j₀ z = a ∧ i₀ z = u)
    (σ : Representation ℂ (pt ⟶ (PG).X) V)
    (hσ : ∀ v ∈ kFiniteVectors (σ.comp j₀), ContMDiff (Chart PG) 𝓘(ℝ, V) ∞ (fun a ↦ σ a v))
    (a : IntertwiningMap ((pointRepresentation Z.coaction).comp ξ) (σ.comp j₀))
    (ha : Function.Injective a) (hfin : ∀ w ∈ kFiniteVectors (σ.comp j₀), ∃ z, a z = w) :
    let N := J.data.outer
    let χ := J.data.outerSplit.character ν
    CartanPair.HasNormalizedSectionEquivalence (IG := Chart SpG) (K := points ℝ XK ℝ)
      (P₀) J.leviPair N χ Z ε p₀ k₀ σ a.toLinearMap := by
  proof_checkpoint "ordinary smooth: statement"
  intro N χ
  have hbase := centralOrdinary_exists_smoothCompactEquiv hs hpos mu hmu hlen hform J hJ Z ν
  proof_checkpoint "ordinary smooth: compact picture"
  have hk : ContMDiff (Chart KG) (Chart SpG) ∞ k₀ :=
    realGroupHom_smooth (originalSymplecticCompactInclusion n)
  have hfac := F.originalRealParabolicCompact_localFactorization hs
  proof_checkpoint "ordinary smooth: smooth factorization"
  have H := CartanPair.normalizedSectionEquivalence_of_picture
    (K := points ℝ XK ℝ) (C := Cᵣ) (V := V) (G := pt ⟶ (SpG).X) (D := pt ⟶ (PG).X)
    (IK := chartK) (ID := Chart PG) (IG := Chart SpG)
    (P₀) J.leviPair N χ Z i₀ ε ξ hbase
    p₀ k₀ j₀ hcomm σ hC hk hσ hfac a ha hfin
  proof_checkpoint "ordinary smooth: extension"
  checked_auxiliary => exact H

end ClassicalFPP.SectionFour
