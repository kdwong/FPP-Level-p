import AlgebraicFPP.CartanTwistGroups
import AlgebraicFPP.Symplectic.HCLines
import AlgebraicFPP.SpinOrdinaryCoordinates
import AlgebraicFPP.CompactRealization
import ClassicalFPP.SectionSixRayCharacter
import ClassicalFPP.SectionSevenFamily

/-! The family on a split line of the minimal ordinary series with
a one-dimensional inducing representation. -/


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

include K in
/-- Along a real ordinary line the global theorem specializes to each
selected constituent by the infinitesimal character calculation. -/
theorem hermitianCriterionOnLine_of_statement
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hproj : Function.Surjective N.parabolicData.projection)
    (hZ : finrank ℂ Z.V = 1) (W : InducingWeight N Z S ν ξ)
    (hs : ∀ t, Simple (J t))
    (hsub : ∀ t, Representations.IsSubquotient ((J₀) t) ((ray₀) t)) :
    ∀ t, HermitianCriterionAt (P := P) hP ((J₀) t) := by
  intro t
  apply hermitianCriterionAt_of_statement (P := P) hP K.real_separating h24 (J t) W.C (hs t)
  exact InducingWeight.real_character N Z K.complexPoints S ν ξ K.separating K.regular
    (Z.irreducible_of_line hZ) hproj hspan W t (hsub t)

/-- The infinitesimal character remains real for every selected
subquotient. The compact realization and its sign character come from
evaluation on the original inducing representation. -/
theorem OrdinarySpinRows.family_of_pointwise
    (hP : P.AdjointDefinedOverReal)
    (h24 : ∀ t, HermitianCriterionAt (P := P) hP ((J₀) t))
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hproj : Function.Surjective N.parabolicData.projection)
    (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (hZ : finrank ℂ Z.V = 1) (W : InducingWeight N Z S ν ξ)
    (hs : ∀ t, Simple (J t))
    (hsub : ∀ t, Representations.IsSubquotient ((J₀) t) ((ray₀) t))
    (ho : ∀ t, μ.Occurs ((J₀) t).coaction)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (R : OrdinarySpinRows N Z K.complexPoints d I ζ μ allowed) :
    ∃ F : Family P K.complexPoints (ray₀) (J₀) μ,
      F.action.ζ = ζ ∧ RationalLineTest d I (restriction F.action)
        (typeAt K.complexPoints μ) K.complexPoints allowed := by
  obtain ⟨C,hC,ht⟩ := OrdinarySpinRows.action N Z K.complexPoints hP K.separating hspan
    hinter (splitLine N S ν ξ) (fun t ↦ S.compact_trivial _) ζ hr hk (by
      intro t x
      simp only [splitLine, S.differential, hζ, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, zero_mul, add_zero, add_sub_cancel_left]) hZ hd hI R
  have hchar (t : Ray) : W.C.HasRealInfinitesimalCharacter ((J₀) t).action :=
    InducingWeight.real_character N Z K.complexPoints S ν ξ K.separating K.regular
      (Z.irreducible_of_line hZ) hproj hspan W t (hsub t)
  exact ⟨⟨hP,h24,C,K.separating,K.regular,fun k ↦ ⟨(K.point k).ofConv,rfl⟩,
    fun t ↦ (ABPTV.inCoordinates_simple ρP (J t)).mp (hs t),
    fun t ↦ ABPTV.inCoordinates_hc ρP (J t),hsub,ho,fun t ↦ ⟨W.C,hchar t⟩⟩,hC,ht⟩

/-- The same family using Theorem 2.4 on all simple modules of real
infinitesimal character. -/
theorem OrdinarySpinRows.family
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hproj : Function.Surjective N.parabolicData.projection)
    (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (hZ : finrank ℂ Z.V = 1) (W : InducingWeight N Z S ν ξ)
    (hs : ∀ t, Simple (J t))
    (hsub : ∀ t, Representations.IsSubquotient ((J₀) t) ((ray₀) t))
    (ho : ∀ t, μ.Occurs ((J₀) t).coaction)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (R : OrdinarySpinRows N Z K.complexPoints d I ζ μ allowed) :
    ∃ F : Family P K.complexPoints (ray₀) (J₀) μ,
      F.action.ζ = ζ ∧ RationalLineTest d I (restriction F.action)
        (typeAt K.complexPoints μ) K.complexPoints allowed := by
  exact OrdinarySpinRows.family_of_pointwise N Z K S ν ξ J hP
    (hermitianCriterionOnLine_of_statement N Z K S ν ξ J hP h24 hspan hproj hZ W hs hsub)
    hspan hinter hproj ζ hr hk hζ hZ W hs hsub ho hd hI R

end ClassicalFPP.SectionSeven
