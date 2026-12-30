import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSixFamilyForms
import ClassicalFPP.SectionSixSymmetricAction
import ClassicalFPP.SectionSixPairSigns
import ClassicalFPP.SectionSixOccurrence
import ClassicalFPP.SectionSixLongOperator
import ClassicalFPP.SectionSixMultiplicity
import ClassicalFPP.SectionSixAdjointDetection

/-! The deformation on the retained orthogonal factor. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {S J : Ray → Representations.{0} P.pairCoordinates}

namespace IntegralDatum.Column

variable {R : IntegralDatum} {I : Finset (Fin R.f)} {T : R.Column I}
  {ι D W : Type} [Fintype ι] [AddCommGroup D] [Module ℂ D] [AddCommGroup W] [Module ℂ W]

/-- The signed constituents of the two harmonic shapes can be treated
together. The signed line in the adjoint evaluation can be the complex
conjugate of the line in compact reciprocity. The conclusion concerns
the selected algebraic module at the original parameter. -/
theorem deformation (H : R.Admissible I)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (C : CompactAction κ (P.pairCoordinatesConjugation hP) S)
    (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (hK : ∀ k, ∃ p : A →ₐ[ℝ] ℝ, (κ k).ofConv = complexPoint A p)
    (δ : CompactType A)
    (hirr : ∀ t, (J t).IsIrreducible)
    (hadm : ∀ t, (J t).IsHarishChandra)
    (hsub : ∀ t, Representations.IsSubquotient (J t) (S t))
    (ho : ∀ t, δ.Occurs (J t).coaction)
    (hχ : ∀ t, ∃ D : PositiveCartan 𝔤, D.HasRealInfinitesimalCharacter (J t).action)
    (ht : ∀ t, TwistInvariant (S t) (θ))
    (τ : ι → CompactType A) (allowed : Set ι)
    {z : ℂ}
    (F : R.HarmonicRestriction z ((typeAt κ δ).IntertwiningMap (compactAt κ (S o))) D)
    (ev : ∃ (z' : ℂ) (u : R.AxisWedge), R.HodgeSign z' ∧ u ∈ R.axisFibre z' ∧
    u ≠ 0 ∧ Nonempty (T.Evaluation
      (isotypic (typeAt κ δ) (compactAt κ (S o))) C.direction allowed
      (fun i ↦ isotypic (typeAt κ (τ i)) (compactAt κ (S o))) u))
    (ω : Representation ℂ K W)
    (L : ∀ i ∈ allowed, R.ColumnOperator I (typeAt κ (τ i))
      (compactAt κ (S o)) ω (fun t ↦ compactAt κ (J t))) :
    ∃ i ∈ allowed, SectionFive.ResidualSigns (P.pairCoordinatesConjugation hP) (J o) δ (τ i) := by
  obtain ⟨j, _⟩ := H.nonempty
  obtain ⟨m, hm⟩ := occurs_in_source κ hsep hc δ (hsub o) (ho o)
  let : Nontrivial ((typeAt κ δ).IntertwiningMap (compactAt κ (S o))) := ⟨m, 0, hm⟩
  have hmult := F.multiplicity_one (Nat.zero_lt_of_lt j.isLt)
  have hH := selected_family_forms hP h24 C hsep hc hK δ hirr hadm hsub ho hχ ht hmult
  have hfixed := conjugation_fixes_points hP hK
  have hreal : ∀ Z, (P.pairCoordinatesConjugation hP).lie Z = complexificationConjugation g₀ Z :=
    fun _ ↦ rfl
  obtain ⟨B, hs, hp, hi, hsym⟩ := C.reference hsep hc hfixed hreal
  obtain ⟨z', u, hz', hu, hn, ⟨E⟩⟩ := ev
  obtain ⟨i, hi', Y, v, w, hw⟩ :=
    E.detect hz' hu hn B hp
  obtain ⟨_, _, _, _, hcol, Aop⟩ := L i hi'
  let : IsSemisimpleRepresentation (compactAt κ (S o)) :=
    restriction_semisimple_of_compactPoints κ hc (S o).coaction
  let : IsIrreducible (typeAt κ (τ i)) :=
    restriction_irreducible κ hsep (τ i).action (τ i).simple
  exact ⟨i, hi', C.residual_signs hsep hc hfixed hreal δ (τ i) hmult hirr hsub ho hH
    B hs hp hi Y v w (hsym Y) hw Aop.dimension (Aop.constant_dimension hcol H)⟩

end IntegralDatum.Column
end ClassicalFPP.SectionSix
