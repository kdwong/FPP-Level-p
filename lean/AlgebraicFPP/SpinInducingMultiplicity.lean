import AlgebraicFPP.SpinOrdinaryCoordinates
import AlgebraicFPP.CompactRealization
import ClassicalFPP.SectionSixOrdinaryFrame
import ClassicalFPP.SectionSixOccurrence
import ClassicalFPP.SectionSevenRationalLine
import ClassicalFPP.InducingMultiplicityOne

/-! The compact inducing multiplicity on the minimal spin line. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (K : ABPTV.CompactRealization A) [MeasurableSpace K.K] [BorelSpace K.K] [PreconnectedSpace K.K]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "r₀" => N.parabolicData.compact.coordinate
variable {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A}
  {allowed : CompactType A → Prop}

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : OrdinaryInduction.SplitData N a)
  (ν ξ : Dual ℂ a)
  (J : Ray → HC.{0} ρP.pair)
local notation "ray₀" => ordinaryRay N Z (splitLine N S ν ξ)
local notation "J₀" => fun t ↦ ABPTV.inCoordinates (P := P.pairCoordinates) ρP (J t)

/-- Evaluation identifies the multiplicity in a normalized ordinary
induction, computed on compact points, with the inducing multiplicity. -/
theorem inducingMultiplicityOne_of_point_multiplicity
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (χ : PairCharacter N.parabolicData.parabolicPair) (hχ : (χ.value : B) = 1)
    (hm : finrank ℂ ((typeAt K.complexPoints μ).IntertwiningMap
      (compactAt K.complexPoints ((N.parameterFunctor χ P.preservesBracket).obj Z))) = 1) :
    CartanPair.InducingMultiplicityOne M (r₀) Z μ.action := by
  let T := (N.parameterFunctor χ P.preservesBracket).obj Z
  let _ := μ.action
  let _ := T.coaction
  have e := restrictionHomEquiv K.complexPoints K.separating μ.action T.coaction
  exact (P.parameter_multiplicity_eq M N ρP.separates hspan hinter (r₀) rfl Z χ hχ
    μ.action).symm.trans (e.finrank_eq.trans hm)

/-- The sign calculation and nonzero occurrence at the initial
parameter force multiplicity one on the original inducing line. -/
theorem OrdinarySpinRows.inducingMultiplicityOne
    (hP : P.AdjointDefinedOverReal)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (hZ : finrank ℂ Z.V = 1)
    (hsub : Representations.IsSubquotient ((J₀) origin) ((ray₀) origin))
    (ho : μ.Occurs ((J₀) origin).coaction)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (R : OrdinarySpinRows N Z K.complexPoints d I ζ μ allowed) :
    CartanPair.InducingMultiplicityOne M (r₀) Z μ.action := by
  letI : FiniteDimensional ℂ Z.V := Module.finite_of_finrank_pos (by rw [hZ]; norm_num)
  obtain ⟨C, _, ht⟩ := OrdinarySpinRows.action N Z K.complexPoints hP K.separating hspan
    hinter (splitLine N S ν ξ) (fun t ↦ S.compact_trivial _) ζ hr hk (by
      intro t x
      simp only [splitLine, S.differential, hζ, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, zero_mul, add_zero, add_sub_cancel_left]) hZ hd hI R
  obtain ⟨m, hm⟩ := SectionSix.occurs_in_source K.complexPoints K.separating K.regular μ hsub ho
  have hdim := ((ht.toLineTest K.complexPoints K.separating K.regular).detect hI m hm).1
  exact inducingMultiplicityOne_of_point_multiplicity (μ := μ) N Z K hspan hinter
    (splitLine N S ν ξ (origin.val : ℂ)) (S.compact_trivial _) hdim

end ClassicalFPP.SectionSeven
