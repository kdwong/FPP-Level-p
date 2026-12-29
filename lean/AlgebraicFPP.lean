import SharedGK
import SharedGK.FullParabolic.FullSignatures
import SharedGK.LowestTypes.Correspondence
import SharedGK.HermitianForms.NormalizedForms
import SharedGK.Comparison.CanonicalLeft
import SharedGK.MultiplicitySpaces.LeftMultiplicitySignatures
import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCSimpleGoodRange

/-! Theorem 2.3 for algebraic Harish–Chandra modules.

The left derived statement with both signature inequalities on the spaces of
compact intertwiners is `theorem23_left_multiplicities`. Equation (1) is
spelled out in `theorem23_multiplicity_signature`. For the full parabolic use
`theorem23_identity_multiplicities`. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP
open ABPTV

universe u

/-- Theorem 2.3 for the given algebraic Harish–Chandra pair. -/
theorem theorem23 {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] :
    ABPTV.Theorem23Statement P :=
  ABPTV.theorem23 P

/-- The proper and full parabolic cases of Theorem 2.3 in every algebraic
presentation, with uniqueness among joint representations. -/
theorem theorem23_algebraic {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) : JointStatement P :=
  jointStatement_of_statement (P := P) (fun [R : P.pairCoordinates.Presentation] ↦ ClassicalFPP.theorem23 P)

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

local notation "𝒜" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- Theorem 2.3 for a proper parabolic on the actual groups of complex points. -/
theorem theorem23_proper (C : BottomLayerCartan D Q)
    (Y : HC.{0} (ambient P C.ambient_isLinearlyReductive)) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Y.obj.toJointRepresentation.JointlyIrreducible)
    (hl : D.IsLowestJoint (ambientPresentation P C.ambient_isLinearlyReductive) Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    SelectedConstituent C Y δ μ a
      (fun Z ↦ (induced Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
        Q.degree Z).toJointRepresentation) :=
  selected_on_points (fun [R : P.pairCoordinates.Presentation] ↦ ClassicalFPP.theorem23 P) C Y δ μ a hs hl hw ha hq

/-- The identity assertion of Theorem 2.3 on the actual group of complex points. -/
theorem theorem23_full (D : CompactWeightData P) (hr : RationalComodule.IsLinearlyReductive.{0} 𝒜)
    (Y : HC.{0} (ambient P hr))
    (δ : CompactType A₀) (hl : D.IsLowestJoint (ambientPresentation P hr) Y.obj.toJointRepresentation δ) :
    letI := ambientPresentation P hr
    FullConstituent D Y δ :=
  full_on_points (fun [R : P.pairCoordinates.Presentation] ↦ ClassicalFPP.theorem23 P) D hr Y δ hl

/-- The proper-parabolic assertion of Theorem 2.3 in the common
Harish-Chandra category, with categorical simplicity, both uniqueness
assertions and the two signature inequalities on the intersection of
each indicated isotypic space with the image of the derived compact map. -/
theorem theorem23_harishChandra (C : BottomLayerCartan D Q)
    (Y : HC.{0} (ambient P C.ambient_isLinearlyReductive))
    (δ : CompactType A₀) (μ a : C.Weight) (hs : Simple Y)
    (hl : D.IsLowestJoint (ambientPresentation P C.ambient_isLinearlyReductive)
      Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    Selected C Y δ μ a :=
  selected_of_selectedHC C Y δ μ a
    (selectedHC_of_statement C (fun [R : P.pairCoordinates.Presentation] ↦ ClassicalFPP.theorem23 P) Y δ μ a hs hl hw ha hq)

/-- With the whole Lie algebra and compact group the two normalized derived
functors in degree zero are naturally isomorphic to the identity. The given object,
each isotypic subspace and the specified Hermitian form are retained. -/
theorem theorem23_harishChandra_full (D : CompactWeightData P)
    (hr : RationalComodule.IsLinearlyReductive.{0} 𝒜) (Y : HC.{0} (ambient P hr))
    (δ : CompactType A₀)
    (hl : D.IsLowestJoint (ambientPresentation P hr) Y.obj.toJointRepresentation δ) :
    letI := ambientPresentation P hr
    let H := ambient P hr
    Nonempty (H.fullStable.restrict ⋙
      (HarishChandraPair.CompactMap.identity H).rightCohomologicalInduction
        H.fullProjection 0 ≅ 𝟭 (GK.{0} H)) ∧
    Nonempty (H.fullStable.restrict ⋙
      (HarishChandraPair.CompactMap.identity H).leftCohomologicalInduction
        (HarishChandraPair.FullParabolic.opposed H) 0 ≅ 𝟭 (GK.{0} H)) ∧
    FullConstituent D Y δ :=
  ⟨⟨HarishChandraPair.FullParabolic.inductionIso (ambient P hr)⟩,
    ⟨HarishChandraPair.FullParabolic.leftInductionIso (ambient P hr)⟩,
    theorem23_full D hr Y δ hl⟩

/-- Theorem 2.3 for normalized left cohomological induction in degree S.
The same subquotient realizes the prescribed lowest type, all the other
lowest types, and the isotypic signature comparison. -/
theorem theorem23_left (C : BottomLayerCartan D Q)
    (Y : HC.{0} (ambient P C.ambient_isLinearlyReductive))
    (δ : CompactType A₀) (μ a : C.Weight) (hs : Simple Y)
    (hl : D.IsLowestJoint (ambientPresentation P C.ambient_isLinearlyReductive)
      Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    SelectedLeft C Y δ μ a :=
  selectedLeft_of_selected C Y δ μ a hs hl hw
    (theorem23_harishChandra C Y δ μ a hs hl hw ha hq)

section Signature

variable (C : BottomLayerCartan D Q)
local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

/-- Signature inclusion of Theorem 2.3 for the selected quotient. For a fixed invariant form on
the ambient module, one invariant Levi form works for every dominant
shift. The ambient type occurs and the isometric embedding takes values
in the image of the derived compact morphism in the same quotient. -/
theorem theorem23_signature (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a)
    (h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ)
    (hh : JointForm (P := P) R (ambientJoint C Y) h) :
    ∃ W : HC.{0} J, Simple W ∧
      ∃ (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h) (S : GK.{0} H)
        (i : S ⟶ (A).obj W.obj) (p : S ⟶ Y.obj),
        RealizesLowestTypes C Y W μ a ξ lam i p ∧
        ∃ b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ, IsLeviForm C W.obj b ∧
          ∀ (τ : LeviCompactType B) (Δ : C.Weight),
            W.obj.toJointRepresentation.ContainsType ((L).action τ.action) →
            C.IsLeviHighestWeight τ (ξ + Δ) → C.compactDominant (μ + Δ) →
            ∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧
              Y.obj.toJointRepresentation.ContainsType ((R).action σ.action) ∧
              let U := isotypic ((L).action τ.action) W.obj.compactAction
              let T := isotypic ((R).action σ.action) Y.obj.compactAction
              let I := imageInQuotient C W.obj i p
              ∃ e : BottomLayerFormEmbedding b h 1 U T,
                (∀ v, (e.map v : Y.obj.V) ∈ I) ∧
                inertia b U ≤ inertia h (T ⊓ I) ∧ inertia h (T ⊓ I) ≤ inertia h T := by
  obtain ⟨W, hW, ξ, lam, S, i, p, hreal, herm, sig, _, _⟩ :=
    theorem23_harishChandra C Y δ μ a hs hl hw ha hq
  obtain ⟨b, hb, hn⟩ := SignatureInclusion.normalized C Y W sig herm h hh
  obtain ⟨_, _, htypes⟩ := sig h b hh hb
  refine ⟨W, hW, ξ, lam, S, i, p, hreal, b, hb, ?_⟩
  intro τ Δ ho ht hd
  obtain ⟨σ, hσ, hocc⟩ := (htypes τ Δ ho ht hd).1
  exact ⟨σ, hσ, hocc, hn τ Δ ho ht hd σ hσ⟩

local notation "𝓛" => leftInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

/-- The isotypic signature inequalities in the selected quotient of left derived induction.
One normalized Levi form works for all dominant shifts. -/
theorem theorem23_left_signature (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a)
    (h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ)
    (hh : JointForm (P := P) R (ambientJoint C Y) h) :
    ∃ W : HC.{0} J, Simple W ∧
      ∃ (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h) (N : GK.{0} H)
        (k : N ⟶ (𝓛).obj W.obj) (p : N ⟶ Y.obj),
        Mono k ∧ Epi p ∧ WeightIdentities C Y W μ a ξ lam ∧
        LowestCorrespondence C Y W (leftImageInQuotient C W.obj k p) ∧
        ∃ b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ, IsLeviForm C W.obj b ∧
          ∀ (τ : LeviCompactType B) (Δ : C.Weight),
            W.obj.toJointRepresentation.ContainsType ((L).action τ.action) →
            C.IsLeviHighestWeight τ (ξ + Δ) → C.compactDominant (μ + Δ) →
            ∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧
              Y.obj.toJointRepresentation.ContainsType ((R).action σ.action) ∧
              let U := isotypic ((L).action τ.action) W.obj.compactAction
              let T := isotypic ((R).action σ.action) Y.obj.compactAction
              let I := leftImageInQuotient C W.obj k p
              ∃ e : BottomLayerFormEmbedding b h 1 U T,
                (∀ v, (e.map v : Y.obj.V) ∈ I) ∧
                inertia b U ≤ inertia h (T ⊓ I) ∧ inertia h (T ⊓ I) ≤ inertia h T := by
  obtain ⟨W, hW, ξ, lam, N, k, p, hk, hp, weights, types, herm, sig, _, _⟩ :=
    theorem23_left C Y δ μ a hs hl hw ha hq
  obtain ⟨b, hb, hn⟩ := SignatureInclusion.normalized C Y W sig herm h hh
  obtain ⟨_, _, htypes⟩ := sig h b hh hb
  refine ⟨W, hW, ξ, lam, N, k, p, hk, hp, weights, types, b, hb, ?_⟩
  intro τ Δ ho ht hd
  obtain ⟨σ, hσ, hocc⟩ := (htypes τ Δ ho ht hd).1
  exact ⟨σ, hσ, hocc, hn τ Δ ho ht hd σ hσ⟩

/-- Theorem 2.3, including (1) of the manuscript. The lowest types, Hermitian
forms, both signature comparisons and both uniqueness statements concern a
single subquotient of the left derived functor in degree S. -/
theorem theorem23_left_multiplicities (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a) :
    SelectedLeftWithMultiplicities C Y δ μ a :=
  selectedLeftWithMultiplicities C Y δ μ a hs hl hw ha hq
    (theorem23_left C Y δ μ a hs hl hw ha hq)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open Representation.IntertwiningMap (toLinearMapl) in
/-- Equation (1) on compact multiplicity spaces. Each of the two indices
is already attained or exceeded by copies in the bottom layer. The inducing
form is fixed before the type and the shift are chosen. By definition,
`MultiplicityInequalities E F b h I` asserts existence of both factors and,
for every pair of factors m and n, Hermitian symmetry and
`inertia m ⊤ ≤ inertia n (copiesIn F I) ∧ inertia n (copiesIn F I) ≤ inertia n ⊤`. -/
theorem theorem23_multiplicity_signature (Y : HC.{0} H) (δ : CompactType A₀) (μ a : C.Weight)
    (hs : Simple Y) (hl : D.IsLowestJoint R Y.obj.toJointRepresentation δ)
    (hw : D.IsHighestWeight δ μ) (ha : C.IsLambdaA μ a) (hq : C.ContainsLambdaAParabolic a)
    (h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ)
    (hh : JointForm (P := P) R (ambientJoint C Y) h) :
    ∃ W : HC.{0} J, Simple W ∧
      ∃ (ξ : C.Weight) (lam : Module.Dual ℂ Q.C.h) (N : GK.{0} H)
        (k : N ⟶ (𝓛).obj W.obj) (p : N ⟶ Y.obj),
        Mono k ∧ Epi p ∧ WeightIdentities C Y W μ a ξ lam ∧
        LowestCorrespondence C Y W (leftImageInQuotient C W.obj k p) ∧
        ∃ b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ, IsLeviForm C W.obj b ∧
          ∀ (τ : LeviCompactType B) (Δ : C.Weight),
            W.obj.toJointRepresentation.ContainsType ((L).action τ.action) →
            C.IsLeviHighestWeight τ (ξ + Δ) → C.compactDominant (μ + Δ) →
            ∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧
              Y.obj.toJointRepresentation.ContainsType ((R).action σ.action) ∧
              let E := toLinearMapl ((L).action τ.action) W.obj.compactAction
              let F := toLinearMapl ((R).action σ.action) Y.obj.compactAction
              let I := leftImageInQuotient C W.obj k p
              MultiplicityInequalities E F b h I := by
  obtain ⟨W, hW, ξ, lam, N, k, p, hk, hp, weights, types, _, _, sig, _, _⟩ :=
    theorem23_left_multiplicities C Y δ μ a hs hl hw ha hq
  obtain ⟨b, hb, ht⟩ := sig h hh
  refine ⟨W, hW, ξ, lam, N, k, p, hk, hp, weights, types, b, hb, ?_⟩
  intro τ Δ ho hτ hd
  obtain ⟨⟨σ, hσ, hocc⟩, he⟩ := ht τ Δ ho hτ hd
  exact ⟨σ, hσ, hocc, he σ hσ⟩

end Signature

end ClassicalFPP
