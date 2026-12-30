import AlgebraicFPP.FineCoroot
import AlgebraicFPP.OrthogonalCut
import AlgebraicFPP.JointNormalization
import ClassicalFPP.SectionEightConclusion

/-! Section 8 on the algebraic Harish-Chandra object. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2600
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionSix SectionEight SectionEight.StarCoordinates SectionThree

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (X : HC.{0} (ambient P ha))
  (C : StarCoordinates D n)
  {μ : CompactType A₀} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d δ r : ℕ} {t : ℤ} {x : Fin r → ℝ}

local notation "E" => ambientPresentation P ha
local notation "Y" => inCoordinates (P := P.pairCoordinates) (E) X
local notation "S" => Sites.ofWeight m hm hp
local notation "twist₀" => (t:ℝ)/2

/-- The residual factor is the entire representation. No parabolic
or properness hypothesis is used in this case. -/
theorem star_whole (K : CompactRealization A₀)
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn (E) X H)
    (hlow : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hμ : D.IsHighestWeight μ (C.weight m))
    (L : Longest (S) n t) (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin n)
    (hδ : δ ≤ 1) (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (G : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (b : Module.Basis (Fin n) ℂ (Module.Dual ℂ G.h))
    (hb : Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin 0) b)
    (Λ : G.DominantRealParameter) (ψ : Module.Dual ℂ G.h)
    (hc : G.centralCharacter ψ = G.centralCharacter Λ.val.val)
    (hspec : ∀ j, |(b.repr ψ (L.index (e j))).re| = entry x δ (twist₀) j)
    (pos : letI := (E)
      2 ≤ n → ∀ ε, Permitted (S) n t ε → PlanePosition D X μ (C.weight m)
      (C.weight (newRow (S) m n t ε)) x δ (twist₀) (ε:ℝ))
    (hout : Λ.OutsideFPP) :
    IndefiniteOn H (firstLevel (E) D X) := by
  letI := (E)
  have h₀ : D.IsLowest (Y).coaction μ :=
    (D.lowest_joint_iff (R := (E)) (Y) μ).mp hlow
  exact C.whole_interval K.algebraicPoints hconn (coordinateForm (E) X H hH) hH.2.2
    h₀ hμ L e hδ hx hn G b hb Λ ψ hc hspec pos hout

variable [Nontrivial (Fin n)]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation] (T : BottomLayerCartan D Q) {ψ : Module.Dual ℂ Q.C.h}

local notation "v₀" => fun i : Fin n ↦ ((C.foldedBasis T).repr ψ i).re

/-- In the presence of an exterior block the parameter of the fine Levi
serves simultaneously for the spectral argument and all coarsenings. -/
theorem star_proper
    (hX : Simple X) (hlow : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hμ : D.IsHighestWeight μ (C.weight m)) (L : Longest (S) d t)
    (hz : T.Dominant (fun _ ↦ True) (C.weight m + 2 • D.rho))
    (hg : ∀ i, (C.coords T.compactGrading i).re =
      if i ∈ Set.range L.index then 0 else (S).signedContent i)
    (hψ : letI := (E)
      ψ = T.fineParameter (C.intervalInput T L ((simple_iff_irreducible (E) X).mp hX)
      ((D.lowest_joint_iff (R := (E)) (Y) μ).mp hlow)
      hμ hz hg) (ABPTV.theorem23 P))
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn (E) X H)
    (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin d) (hδ : δ ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (hspec : ∀ j, |(v₀) (L.index (e j))| = entry x δ (twist₀) j)
    (pos : letI := (E)
      2 ≤ d → ∀ ε, Permitted (S) d t ε → PlanePosition D X μ (C.weight m)
      (C.weight (newRow (S) m d t ε)) x δ (twist₀) (ε:ℝ))
    (ch : letI := (E)
      C.UnitChains X μ L (v₀))
    (hi : GoodRangeSimple (P := P) ha)
    (Λ : Q.C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ HasProperWeaklyGood ha X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H (firstLevel (E) D X) := by
  letI := (E)
  have h₀ : D.IsLowest (Y).coaction μ :=
    (D.lowest_joint_iff (R := (E)) (Y) μ).mp hlow
  have hI := (simple_iff_irreducible (E) X).mp hX
  let I := C.intervalInput T L hI h₀ hμ hz hg
  have hc : Q.C.centralCharacter ψ = Q.C.centralCharacter Λ.val.val := by
    rw [hψ]
    exact T.fine_character_eq I (ABPTV.theorem23 P) hχ
  have hs : OuterStages ha X Q.C Q.grading ψ := by
    rw [hψ]
    exact outerStages_of_singularization ha Q _ (T.outerStages I (ABPTV.theorem23 P))
  rcases C.interval_alternative T L h₀ hμ (coordinateForm (E) X H hH) hH.2.2
      e hδ hx hn hspec pos ch Λ hc hout with sig|sep
  · exact sig
  have he (i) : |(C.coords T.compactGrading i).re| = (Longest.height (S) d) i := by
    rw [hg,Longest.height,L.contracted_radius]
    split <;> simp [(S).abs_signed]
  exact (hno (orthogonal_realization_of_separation ha X Q.C Q.grading ψ
    (C.foldedBasis T) (C.folded_root_range T) (Longest.height (S) d) (fun _ ↦ abs_nonneg _)
    (fun i ↦ (C.folded_height T i).trans (he i)) (fun a _ ↦ C.cut T _ a)
    hX hi hs sep)).elim

end ClassicalFPP.ABPTV
