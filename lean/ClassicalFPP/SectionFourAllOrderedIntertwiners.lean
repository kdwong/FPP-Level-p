import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourOrderedStandardEquivalence
import ClassicalFPP.SectionFourEnlargedIntertwiners

/-! A fixed quotient family with all compatible choices of order. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {r : ℕ}
local notation "Ax" => Fin (r + 1) ⊕ Fin (r + 1)
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))

local notation "P" => (originalSymplecticCartanPair (r + 1)).pairCoordinates
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "orig" e:max d:max => (lemma47SplitAxis I e d)
local notation "Refines" e:max d:max S:max => (∀ a c : Ax,
  w (slopes e S) a < w (slopes e S) c → w (orig e d) a < w (orig e d) c)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))
    (t : Lemma47SplitBlock R j b → ℂ) (ht : ∀ i, conj (t i) = t i)
    (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (hk₂ : ∀ i, 2 ≤ k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (hHpos : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
    (uH : H.obj.V) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)

local notation "Ray" => Set.Ici (0 : ℝ)

local notation:max "initialAt" v:arg =>
  lemma47SplitStandardModule e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    (plateauTrivialLineParameters S t ((v : Ray).val : ℂ))

variable (δ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) (η : Fin (r + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (r + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (r + 1) (fun i ↦ (η i : ℂ))))
    (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ Fin (r + 1))
    (hη : ∀ i, η i = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))

/-- The prescribed operator condition with the full quantifier on
orderings refining the real parameter. Only ties can be reordered. -/
def HasOrderedIntertwiners (Q : Ray → Representations.{0} P) : Prop :=
  ∀ (u : J → ℝ) (hu : ∀ i, 0 < u i) (hf : Function.Injective u),
    PrescribedRayOrder e u S t →
    ∀ (s : ComplementaryWallSequence (orig e u) (axes e S)) (href : Refines e u S),
      Nonempty (PrescribedTrivialLineKnappSteinData e u hu hf S k t s href
        (lemma47SplitInducingCoefficient e u hu hf (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)) δ Q)

private theorem surjective_on_reordering {B g : Type}
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] {D : GKCoordinates B g} [D.Presentation]
    {U Y V : Representations.{0} D} (f : U ≅ Y) (q : Y ⟶ V)
    (hq : Function.Surjective (Representations.linearMap q)) :
    Function.Surjective (Representations.linearMap (f.hom ≫ q)) := by
  rw [Representations.linearMap_comp]
  refine hq.comp ?_
  intro z
  refine ⟨Representations.linearMap f.inv z, ?_⟩
  have h := congrArg Representations.linearMap f.inv_hom_id
  rw [Representations.linearMap_comp, Representations.linearMap_id] at h
  exact LinearMap.congr_fun h z

/-- An identification commuting with a surjection is unique. -/
theorem unique_iso_over_quotient {B g : Type}
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] {D : GKCoordinates B g} [D.Presentation]
    {U Y V : Representations.{0} D} (q : U ⟶ Y) (π : U ⟶ V)
    (hq : Function.Surjective (Representations.linearMap q))
    (h : ∃ f : Y ≅ V, q ≫ f.hom = π) :
    ∃! f : Y ≅ V, q ≫ f.hom = π := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  apply Iso.ext
  apply Representations.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hq y
  exact LinearMap.congr_fun (congrArg Representations.linearMap (hg.trans hf.symm)) x

include hH hHpos huH hscalar hlower hk₂ ht hδ hη in
/-- A quotient map in one order suffices for the prescribed
intertwiners in every order refining the signed exponents. -/
theorem enlarged_all_ordered_intertwiners
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (ord : PrescribedRayOrder e d S t)
    (Q : Ray → Representations.{0} P) (hQ : ∀ v, (Q v).IsIrreducible)
    (hocc : ∀ v, δ.Occurs (Q v).coaction)
    (q : ∀ v, initialAt v ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v))) :
    HasOrderedIntertwiners e S t k hk H δ Q := by
  intro u hu hf ord' s href
  have hZ := DiscreteSplitFibre.symplectic e u hu hf (m + 1) (Nat.lt_succ_self m)
    (m + 1) k hk hk₂ H hH hHpos uH huH hscalar hlower
  let f (v : Ray) := Classical.choice (ordered_standard_equivalence (hIntegrals := hIntegrals) e u hu hf d hd he
    (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H) S t ht hZ ord' ord v)
  exact enlarged_prescribed_intertwiners
    (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) e u hu hf S s href t ht k hk hk₂
    H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη ord' Q hQ hocc
    (fun v ↦ (f v).hom ≫ q v) (fun v ↦ surjective_on_reordering (f v) (q v) (hq v))

end ClassicalFPP.SectionFour
