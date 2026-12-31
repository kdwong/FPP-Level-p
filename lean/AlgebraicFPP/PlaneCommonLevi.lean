import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactChange
import AlgebraicFPP.SplitInductionGeometry

/-! Ordinary parabolics of distinct regular orderings with the same compact Levi. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) [P.pairCoordinates.Presentation]
  (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u

/-- A parabolic attached to a split grading with coordinates for its
Levi chosen independently of the ordering of the eigenvalues. -/
structure IsFlag {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {L : GKCoordinates B W} [L.Presentation]
    (H : ℂ ⊗[ℝ] g) (F : NormalizedData P.pairCoordinates L) : Prop where
  centralizer : W = SRV.elementCentralizer H
  parabolic : F.parabolicData.parabolic = nonnegativeAdjointSubalgebra H
  compact : F.parabolicData.compact.coordinate = u
  fixed : ∀ x : F.parabolicData.parabolic, x.val ∈ W →
    (F.parabolicData.projection x).val = x.val
  difference : ∀ x : F.parabolicData.parabolic,
    x.val - (F.parabolicData.projection x).val ∈ positiveAdjointSpace H
  radical : LinearMap.range F.parabolicData.radicalEmbedding = positiveAdjointSpace H
  meets : F.MeetsCompact

variable (hB : AlgebraicPointsSeparate B) [(compactPair P u).Presentation]
  (H : ℂ ⊗[ℝ] g) (hr : complexificationConjugation g H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  (hH : (compactPair P u).adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))
  (W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g))
  (hi : ∀ D, (compactPair P u).inclusion D ∈ W)
  (hw : ∀ p X, X ∈ W → atPoint p (compactPair P u).adjoint X ∈ W)
  (ht : ∀ X : P.k, X.val ∈ W → X.val ∈ (compactPair P u).inclusion.range)
  [hL : (stablePair P u hB W hi hw).Presentation]

include hH hr hp ht in
theorem exists_flag (eq : W = SRV.elementCentralizer H) :
    ∃ F : NormalizedData P.pairCoordinates (stablePair P u hB W hi hw), IsFlag P u H F := by
  subst W
  have hA := eigenspaces_span P H hr hp
  have he := eigenvalues_real P H hr hp
  letI : (leviPair P u H hB hH).Presentation := hL
  let F := normalized P u H hB hH hA he hr
  let Z := SRV.elementCentralizer H
  have hfix (x : F.parabolicData.parabolic) (hx : x.val ∈ Z) :
      (F.parabolicData.projection x).val = x.val :=
    congrArg (fun y : Z ↦ y.val) (adjointGradingLeviProjection_left H hA he ⟨x.val,hx⟩)
  have hrad : LinearMap.range F.parabolicData.radicalEmbedding = positiveAdjointSpace H :=
    (radical_range P u H hB hH hA he).trans (adjointGradingRadical_eq_positiveAdjointSpace H hA he)
  refine ⟨F,rfl,rfl,rfl,hfix,?_,hrad,?_,?_⟩
  · intro x
    let y := F.parabolicData.projection x
    let z : F.parabolicData.parabolic := ⟨y.val,adjointCentralizer_le_nonnegative H y.property⟩
    have hz : F.parabolicData.projection z = y := Subtype.ext (hfix z y.property)
    rw [← hrad,F.parabolicData.radical_range]
    refine ⟨x - z,?_,rfl⟩
    change F.parabolicData.projection (x - z) = 0
    rw [map_sub,hz]
    exact sub_self y
  · change (nonnegativeAdjointSubalgebra H).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact compact_sum P H hr hp
  · intro x hx
    change x.val ∈ P.inclusion.range at hx
    rw [show P.inclusion.range = P.k from P.range_eq_fixed] at hx
    have hx' : ⁅H,x.val⁆ = 0 := (compact_mem_iff P H hp hx).mp x.property
    obtain ⟨D,hD⟩ := ht ⟨x.val,hx⟩ hx'
    exact ⟨D,Subtype.ext hD⟩

#print axioms exists_flag
end ClassicalFPP.OrdinaryGrading
