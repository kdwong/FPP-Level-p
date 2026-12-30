import AlgebraicFPP.OrdinaryOppositeIntegral
import AlgebraicFPP.SplitLineConstituent
import AlgebraicFPP.MixedSubquotients
import AlgebraicFPP.Symplectic.OrdinaryMultiplicity

/-! The compact real form pairing at a real parameter of ordinary induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule ClassicalFPP.ABPTV
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5000
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L) (K : CompactRealization A₀)

local notation "q" => N.parabolicData.parabolic
local notation "π₀" => N.parabolicData.projection
local notation "κ" => K.complexPoints
local notation "I" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)

variable {a : Type} [AddCommGroup a] [Module ℂ a]
  (S : SplitData N a) (ν : Module.Dual ℂ a)

local notation "M" μ:max => (I (S.character μ))

open ClassicalFPP.SectionSeven CompactMultiplicity

variable (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)
local notation "Γ" => P.pairCoordinatesConjugation hr

/-- For a real split character the two normalized inductions have a
separating invariant mixed pairing, independently of irreducibility. -/
theorem split_opposite_pairing
    (hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ U : q, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (t : TraceCoordinates P.pairCoordinates (q))
    (hsurj : Function.Surjective (π₀))
    (hl : ∀ Y, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l Y) = 0)
    (hq : ∀ U ∈ q, (Γ).lie U ∈ q)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re)
    (hskew : ∀ (U V : q), (Γ).lie U.val = V.val → ∀ x y,
      b (Z.action (π₀ V) x) y + b x (Z.action (π₀ U) y) = 0)
    (hν : ∀ (U V : q), (Γ).lie U.val = V.val →
      ν (S.projection V) = conj (ν (S.projection U))) :
    Nonempty (SectionFive.OrdinaryKnappSteinOppositePairing P.pairCoordinates
      (κ) (M ν) (M (-ν))) := by
  refine N.opposite_pairing_of_conjugate_differentials Z K hr
    (S.character ν) (S.character (-ν)) (S.compact_trivial ν) (S.compact_trivial (-ν))
    hspan hinter t hsurj hl hq b hs hb hskew ?_
  intro U V hUV
  rw [S.differential, S.differential, LinearMap.neg_apply, hν U V hUV,
    map_neg, Complex.conj_conj]

local notation "Xc" X:max => ABPTV.inCoordinates (P := P.pairCoordinates) R X

include K hr in
/-- A compact type of inducing multiplicity one determines the compact
real form pairing on the selected simple constituent. Only the original
ordinary parabolic and the generic comparison enter this assertion. -/
theorem compactRealFormPairing_of_ordinary
    (hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ U : q, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (X : HC.{0} R.pair) (hs : Simple X) (hZ : Z.CompactAdmissible)
    (hx : Representations.IsSubquotient (Xc X) (M ν))
    (δ : CompactType A₀) (ho : δ.Occurs (Xc X).coaction)
    (hm : CartanPair.InducingMultiplicityOne L N.parabolicData.compact.coordinate Z δ.action)
    (hpair : Nonempty (SectionFive.OrdinaryKnappSteinOppositePairing P.pairCoordinates
      (κ) (M ν) (M (-ν))))
    (hline : N.HasRegularCartanComparison Z S ν h) :
    HasCompactRealFormPairing (P := P) X := by
  have hp : (q).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (q).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact hspan
  have hi := (inCoordinates_simple (P := P.pairCoordinates) R X).mp hs
  have hu := N.twisted_subquotient_of_regular_comparison Z K S ν h
    hspan hinter (Xc X) hi hx δ ho hm hline
  have hm' := P.parameter_multiplicity_one L N R.separates hspan hinter _ rfl Z
    (S.character ν) (S.compact_trivial ν) δ.action hm
  have ha := N.compactAdmissible_induction P.preservesBracket (S.character ν)
    (S.compact_trivial ν) Z hZ hp
  obtain ⟨H⟩ := hpair
  exact compactRealFormPairing_of_mixed_subquotients X hr h K (M ν) (M (-ν))
    hs ha hx hu δ ho hm' H.mixed H.separating H.compact_invariant H.real_invariant

end ClassicalFPP.OrdinaryInduction.NormalizedData
