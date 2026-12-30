import SharedGK.Modules.Basic
import AlgebraicFPP.GenericSimpleConstituents
import AlgebraicFPP.OrientedSelectedOperator

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

open ABPTV SectionFour

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : CompactRealization A)


open CategoryTheory Representations

local notation "RAY" I:arg => ordinaryRay N Z
  (splitLine N S (R.parameterAt E R.x) (R.lineDirection E I))

/-- The initial induction can be put in a different order before forming
the long operator. At each parameter it suffices that the two orders
lie in affine families isomorphic at infinitely many common parameters. -/
def HasSortedProduct (I : Finset (Fin R.f)) (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P) (U : CompactType A) : Prop :=
  ∃ (X Y : Ray → Representations.{0} P.pairCoordinates)
    (op : ∀ t, X t ⟶ Y t),
    (∀ t, SectionThree.GenericOrder ((RAY I) t) (X t)) ∧
    (∀ t, (intertwinerImage (op t)).IsIrreducible) ∧
    (∀ t, letI := U.action
          letI := (X t).coaction
          ∃ (j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin U.dim → ℂ) (X t).V)
            (v : Fin U.dim → ℂ), linearMap (op t) (j v) ≠ 0) ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (ω : Representation ℂ K.K W)
      (p : ∀ t, (compactAt K.complexPoints ((RAY I) o)).Equiv (compactAt K.complexPoints (X t)))
      (b : ∀ t, (compactAt K.complexPoints (Y t)).Equiv ω),
    ∀ (T : R.Column I) (τ : CompactType A),
      Occurs (V := ↥(T.target K.complexPoints G).toSubmodule)
        (typeAt K.complexPoints τ) (T.target K.complexPoints G).toRepresentation →
      Nonempty (R.OrderedColumnFactors I G.large (G.small.comp K.complexPoints)
        (typeAt K.complexPoints τ) (compactAt K.complexPoints ((RAY I) o)) ω
        (fun t ↦ (b t).toIntertwiningMap.comp
          ((restrictMorphism K.complexPoints (op t)).comp (p t).toIntertwiningMap)))

/-- The image in the new order is the constituent selected in the
original induction, including at singular parameters. -/
theorem longProduct_of_sorted
    (hI : R.Admissible I)
    (hP : P.AdjointDefinedOverReal)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (U : CompactType A) (Y : InducingColumns N Z U G.small hP)
    (h : HasSortedProduct N Z S E K I D G U) :
    HasLongProduct N Z S E K I D G U := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  obtain ⟨T⟩ := hI.column
  obtain ⟨C, _⟩ := InducingColumns.coefficients N Z K.complexPoints Y K.separating K.regular
    (fun k ↦ ⟨(K.point k).ofConv, rfl⟩)
  obtain ⟨X, W, op, horder, hirr, hn, V, _, _, ω, p, b, hfac⟩ := h
  intro J hJ hs hu
  refine ⟨V, inferInstance, inferInstance, ω, ?_⟩
  intro T' τ ho
  obtain ⟨L⟩ := hfac T' τ ho
  refine ⟨L.toLong (fun t ↦ compactAt K.complexPoints (J t)) (fun t ↦ ?_)⟩
  let χ := splitLine N S (R.parameterAt E R.x) (R.lineDirection E I) (t.val : ℂ)
  have hc : (χ.value : B) = 1 := S.compact_trivial _
  have hm := oriented_multiplicity_one N Z K.complexPoints χ U K.separating hspan hc
    Y.fibre C (Nat.zero_lt_of_lt T.i.isLt)
    (occurs_in_source K.complexPoints K.separating K.regular U (hs t) (hu t))
  let e := Classical.choice (SectionThree.GenericOrder.simple_constituents_iso K U (horder t)
    (hJ t) (hirr t) (hs t) (operator_image_subquotient (op t)) (hu t)
    (image_contains_column (op t) U (hn t)) hm)
  exact (compactOperatorImage (p t) (restrictMorphism K.complexPoints (op t)) (b t)).trans
    ((intertwinerImageRestrictEquiv K.complexPoints (op t)).trans (compactAtIso K.complexPoints e))

end IntegralDatum
end ClassicalFPP.SectionSix
