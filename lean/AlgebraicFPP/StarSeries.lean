import SharedGK.Modules.Basic
import AlgebraicFPP.Star
import AlgebraicFPP.StarLattice
import AlgebraicFPP.GeneralLowest
import AlgebraicFPP.Symplectic.DominantParameter

/-! The residual interval and the positive factors in Section 8. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2600
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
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

/-- Reduced norm exponents, with multiplicity, and the permitted
exterior-square positions in the compact realization of the residual series.
For an empty interval or a single zero there is no exterior-square condition. -/
def StarResidualData (μ : CompactType A₀) (L : Longest (S) d t)
    (v : Fin n → ℝ) : Prop :=
  letI := (E)
  ∃ (r δ : ℕ) (x : Fin r → ℝ) (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin d),
    δ ≤ 1 ∧ Antitone x ∧ (∀ i, 0 ≤ x i) ∧
    (∀ j, |v (L.index (e j))| = entry x δ (twist₀) j) ∧
    (2 ≤ d → ∀ ε, Permitted (S) d t ε → PlanePosition D X μ (C.weight m)
      (C.weight (newRow (S) m d t ε)) x δ (twist₀) (ε:ℝ))

variable {X C} in
/-- The empty interval contributes no parameter. For one retained site the
sole condition is that its infinitesimal character coordinate be zero. -/
theorem starResidualData_short_iff (μ : CompactType A₀) (L : Longest (S) d t)
    (v : Fin n → ℝ) (hd : d < 2) :
    StarResidualData ha X C μ L v ↔ ∀ i, v (L.index i) = 0 := by
  unfold StarResidualData
  constructor
  · rintro ⟨r,δ,x,e,hδ,_,_,hspec,_⟩ i
    have hr : r = 0 := by have := Longest.length e; omega
    obtain ⟨j,rfl⟩ := e.surjective i
    rcases j with j | (j | j)
    · have := j.isLt; omega
    · have := j.isLt; omega
    have h := hspec (.inr (.inr j))
    simpa only [entry,L.short hd,Int.cast_zero,zero_div,abs_zero,abs_eq_zero] using h
  intro hz
  let e : Fin 0 ⊕ (Fin 0 ⊕ Fin d) ≃ Fin d :=
    { toFun := Sum.elim Fin.elim0 (Sum.elim Fin.elim0 id)
      invFun := fun i ↦ Sum.inr (Sum.inr i)
      left_inv := by rintro (i|(i|i)); exact Fin.elim0 i; exact Fin.elim0 i; rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨0,d,fun _ ↦ 0,e,by omega,antitone_const,fun _ ↦ le_rfl,?_,fun h ↦ (hd.not_ge h).elim⟩
  rintro (i|(i|i))
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  have ht : e (.inr (.inr i)) = i := rfl
  have hentry : entry (fun _ : Fin 0 ↦ (0 : ℝ)) d (twist₀) (.inr (.inr i)) = 0 := by
    simp only [entry, L.short hd, Int.cast_zero, zero_div, abs_zero]
  rw [ht, hentry]
  exact (congrArg (fun t : ℝ ↦ |t|) (hz i)).trans (abs_zero)

/-- The minimal series when the interval exhausts the row. -/
def StarWholeSeries (μ : CompactType A₀) (L : Longest (S) n t) : Prop :=
  ∃ (G : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (b : Module.Basis (Fin n) ℂ (Module.Dual ℂ G.h)) (ψ : Module.Dual ℂ G.h),
    Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin 0) b ∧
    HasInfinitesimalCharacter X.obj.lieAction (G.centralCharacter ψ) ∧
    StarResidualData ha X C μ L (fun i ↦ (b.repr ψ i).re)

variable [Nontrivial (Fin n)]

/-- For a shorter interval one needs the inducing series for the
residual factor and the unitary series for the strictly positive factors.
Their parameters are all those of the same fine Levi. -/
def StarProperSeries (μ : CompactType A₀) (L : Longest (S) d t)
    (hX : Simple X) (hlow : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hμ : D.IsHighestWeight μ (C.weight m)) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
    (Q : ProperThetaStableParabolic P B) (R : Q.ambientPair.Presentation),
    letI := R
    ∃ (T : BottomLayerCartan D Q)
      (hz : T.Dominant (fun _ ↦ True) (C.weight m + 2 • D.rho))
      (hg : ∀ i, (C.coords T.compactGrading i).re =
        if i ∈ Set.range L.index then 0 else (S).signedContent i),
      letI := (E)
      let I := C.intervalInput T L ((simple_iff_irreducible (E) X).mp hX)
        ((D.lowest_joint_iff (R := (E)) (Y) μ).mp hlow) hμ hz hg
      let ψ := T.fineParameter I (ABPTV.theorem23 P)
      let v := fun i ↦ ((C.foldedBasis T).repr ψ i).re
      StarResidualData ha X C μ L v ∧ C.UnitChains X μ L v

variable {J : PositiveCartan (ℂ ⊗[ℝ] g₀)}

/-- Occurrence of the indicated inducing data at a lowest compact type.
The two clauses refer to any interval of maximal length, including ties. -/
def HasStarSeries (J : PositiveCartan (ℂ ⊗[ℝ] g₀)) : Prop :=
  ∀ (X : HC.{0} (ambient P ha)) (hs : Simple X)
    (Λ : J.DominantRealParameter), HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    (∃ H, HermitianOn (ambientPresentation P ha) X H) →
    ∀ (μ : CompactType A₀) (hl : D.IsLowestJoint (ambientPresentation P ha)
      X.obj.toJointRepresentation μ) (m : Fin n → ℤ) (hm : Antitone m)
      (hp : ∀ i j, m i % 2 = m j % 2) (hw : D.IsHighestWeight μ (C.weight m)),
      (∀ t, ∀ L : Longest (Sites.ofWeight m hm hp) n t, StarWholeSeries ha X C μ L) ∧
      (∀ d, d < n → ∀ t, ∀ L : Longest (Sites.ofWeight m hm hp) d t,
        StarProperSeries ha X C μ L hs hl hw)

end ClassicalFPP.ABPTV
