import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.HCInvariant
import AlgebraicFPP.HCLevelCoaction
import ClassicalFPP.InflationMultiplicities

/-! Inflation in Lemma 10.1 on the given Harish–Chandra objects and their forms. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
open TauCeti.Comodule ClassicalFPP.RationalComodule
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g}

/-- Coordinate pullback and tangent map of the covering on the compact groups. -/
structure Inflation (A B : Type) [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℝ B] where
  pull : A →ₐc[ℝ] B
  injective : Function.Injective pull
  tangent : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
  differential (T) : (tangentFunctional (ℂ ⊗[ℝ] B) T).comp
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) pull).toCoalgHom.toLinearMap =
    tangentFunctional (ℂ ⊗[ℝ] A) (tangent T)

namespace Inflation
variable (p : Inflation A B)

abbrev pullℂ := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) p.pull

theorem injectiveℂ : Function.Injective p.pullℂ :=
  complexifiedCoordinate_injective p.pull p.injective

abbrev upstairs (P : CartanPair A g) : CartanPair B g :=
  inflatedCartanPair P p.pullℂ p.tangent p.differential

abbrev weights (D : CompactWeightData P) : CompactWeightData (p.upstairs P) :=
  inflatedCompactWeightData p.pullℂ p.injectiveℂ p.tangent p.differential D

variable (R : P.pairCoordinates.Presentation)
  (S : (p.upstairs P).pairCoordinates.Presentation)
  (X : HC.{0} R.pair)

local notation "M" => inCoordinates (P := P.pairCoordinates) R X
local notation "cₚ" => corestrictRationalComodule p.pullℂ.toCoalgHom (M).coaction

/-- Pullback through a central covering preserves the Harish–Chandra conditions. -/
private theorem coefficients :
    GKCoordinates.HarishChandra (R := S) (p.upstairs P).pairCoordinates (cₚ) X.obj.lieAction := by
    refine (GKCoordinates.harishChandra_iff _ _ _).mpr
      ⟨(GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · let _ := (M).coaction
      let _ := corestrictRationalComodule p.pullℂ.toCoalgHom (M).coaction
      intro T
      apply LinearMap.ext
      intro v
      have h := corestrict_coactComponent p.pullℂ.toCoalgHom (M).coaction
        (tangentFunctional (ℂ ⊗[ℝ] B) T) v
      rw [p.differential T] at h
      exact (LinearMap.congr_fun ((M).differential (p.tangent T)) v).trans h.symm
    · let _ := P.adjoint
      let _ := (M).coaction
      let _ := tensor ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g) X.obj.V
      obtain ⟨F, hF⟩ := (M).covariance
      let _ := corestrictRationalComodule p.pullℂ.toCoalgHom P.adjoint
      let _ := corestrictRationalComodule p.pullℂ.toCoalgHom (M).coaction
      let _ := tensor ℂ (ℂ ⊗[ℝ] B) (ℂ ⊗[ℝ] g) X.obj.V
      exact ⟨corestrictTensorHom p.pullℂ P.adjoint (M).coaction (M).coaction F, hF⟩
    · exact finiteMultiplicities_corestrict p.pullℂ.toCoalgHom p.injectiveℂ (M).coaction (admissible R X)
    · exact ((M).isHarishChandra_iff.mp (inCoordinates_hc (P := P.pairCoordinates) R X)).1

/-- The compact action is pulled back and the Lie algebra action is unchanged. -/
abbrev inflate : HC.{0} S.pair := by
  letI := S
  have h := p.coefficients R S X
  let Z := Representations.ofCoefficients (P := (p.upstairs P).pairCoordinates)
    X.obj.V X.obj.lieAction (cₚ) ((GKCoordinates.harishChandra_iff _ _ _).mp h).1
  exact ⟨Z, Z.isHC_iff.mpr h⟩

theorem coaction :
    (inCoordinates (P := (p.upstairs P).pairCoordinates) S (p.inflate R S X)).coaction = (cₚ) :=
  S.action_injective (inCoordinates_compact (P := (p.upstairs P).pairCoordinates) S (p.inflate R S X))

theorem simple : Simple (p.inflate R S X) ↔ Simple X := by
  rw [simple_iff_irreducible S, simple_iff_irreducible R]
  change JointlySimple (inCoordinates (P := (p.upstairs P).pairCoordinates) S
    (p.inflate R S X)).coaction X.obj.lieAction ↔ JointlySimple (M).coaction X.obj.lieAction
  rw [p.coaction]
  let _ := (M).coaction
  let _ := (cₚ)
  let E := corestrictSubcomoduleOrderIso p.pullℂ.toCoalgHom p.injectiveℂ (M).coaction
  constructor
  · rintro ⟨hU, hX⟩
    refine ⟨hU, fun S hS => ?_⟩
    rcases hX (E S) hS with h | h
    · exact Or.inl (E.injective (h.trans E.map_bot.symm))
    · exact Or.inr (E.injective (h.trans E.map_top.symm))
  · rintro ⟨hU, hX⟩
    refine ⟨hU, fun S hS => ?_⟩
    rcases hX (E.symm S) hS with h | h
    · exact Or.inl (by simpa only [E.apply_symm_apply, E.map_bot] using congrArg E h)
    · exact Or.inr (by simpa only [E.apply_symm_apply, E.map_top] using congrArg E h)

/-- The new compact types of the covering group do not enlarge the first
noncompact level. Every constituent that occurs descends to the quotient. -/
theorem firstLevel_eq (D : CompactWeightData P) :
    firstLevel S (p.weights D) (p.inflate R S X) = firstLevel R D X := by
  rw [firstLevel_coaction, firstLevel_coaction R, p.coaction]
  exact rationalFirstNoncompactLevel_corestrict_eq p.pullℂ p.injectiveℂ p.tangent
    p.differential D (M).coaction

theorem real_action (k : B →ₐ[ℝ] ℝ) (v : X.obj.V) :
    actAtRealPoint S (p.inflate R S X) k v =
      actAtRealPoint R X (k.comp p.pull.toAlgHom) v := by
  have hp : (complexPoint B k).comp p.pullℂ.toAlgHom = complexPoint A (k.comp p.pull.toAlgHom) := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    rfl
  have hl : (complexPoint B k).toLinearMap.comp p.pullℂ.toCoalgHom.toLinearMap =
      (complexPoint A (k.comp p.pull.toAlgHom)).toLinearMap := congrArg AlgHom.toLinearMap hp
  let _ := (M).coaction
  let _ := (cₚ)
  have h := corestrict_coactComponent p.pullℂ.toCoalgHom (M).coaction (complexPoint B k).toLinearMap v
  rw [hl] at h
  unfold actAtRealPoint
  rw [p.coaction]
  exact h

/-- The pullback has the original form on the original vector space. -/
def form (H : InvariantHermitianForm R X) : InvariantHermitianForm S (p.inflate R S X) :=
  ⟨H.toForm,H.property.1,fun k v w ↦ by
    rw [p.real_action, p.real_action]
    exact H.property.2.1 (k.comp p.pull.toAlgHom) v w, H.property.2.2⟩

theorem indefinite_iff (D : CompactWeightData P) (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) :
    IndefiniteOn H (firstLevel S (p.weights D) (p.inflate R S X)) ↔
    IndefiniteOn H (firstLevel R D X) := by rw [p.firstLevel_eq]

/-- Pullback preserves and reflects positivity on the entire first level. -/
theorem positive_iff (H : InvariantHermitianForm R X) (D : CompactWeightData P) :
    (p.form R S X H).PositiveOnFirstNoncompactLevel (p.weights D) ↔
      H.PositiveOnFirstNoncompactLevel D := by
  change (∀ v ∈ firstLevel S (p.weights D) (p.inflate R S X),
    v ≠ 0 → 0 < (H.toForm v v).re) ↔ _
  rw [p.firstLevel_eq]
  rfl

end Inflation
end ClassicalFPP.ABPTV
