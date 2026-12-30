import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedMultiplicity
import AlgebraicFPP.OrientedAdmissibility
import AlgebraicFPP.OrdinaryConstituentFamily
import ClassicalFPP.SectionSixOrdinaryFrame
import AlgebraicFPP.HCObject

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

open ABPTV CategoryTheory SectionFour

/-- Fix the signed lowest compact type in the retained integral factor.
The same type determines an irreducible Harish-Chandra subquotient for
each parameter on the ray. At the origin the subquotient is the
prescribed one. -/
theorem oriented_constituents (K : CompactRealization A)
    (ν ξ : Module.Dual ℂ a)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hi : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    {R : IntegralDatum} {z : ℂ} (δ : CompactType A)
    (F : R.OrientedFibre (pointRepresentation (B := B) (V := Z.V) Z.coaction))
    (W : IntegralDatum.HarmonicColumns F (inducingType N δ) z)
    (hf : 0 < R.f)
    (J₀ : Representations.{0} P.pairCoordinates) (hs : J₀.IsIrreducible)
    (h₀ : Representations.IsSubquotient J₀
      ((N.parameterFunctor (S.character ν) P.preservesBracket).obj Z))
    (ho : δ.Occurs J₀.coaction) :
    ∃ J : Ray → Representations.{0} P.pairCoordinates,
      J o = J₀ ∧ (∀ t, (J t).IsIrreducible) ∧ (∀ t, (J t).IsHarishChandra) ∧
      (∀ t, Representations.IsSubquotient (J t) (ordinaryRay N Z (splitLine N S ν ξ) t)) ∧
      ∀ t, δ.Occurs (J t).coaction := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hm := oriented_multiplicity_one N Z K.complexPoints (S.character ν) δ
    K.separating hspan (S.compact_trivial ν) F W hf
    (occurs_in_source K.complexPoints K.separating K.regular δ h₀ ho)
  have hk : P.inclusion.range = P.k := P.range_eq_fixed
  have hspan' : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ := by
    rw [hk]
    exact hspan
  have hi' (x : N.parabolicData.parabolic) (hx : x.val ∈ P.inclusion.range) :
      x ∈ N.parabolicData.parabolicPair.inclusion.range := hi x (hk ▸ hx)
  have hZ : Z.CompactAdmissible := fun V _ _ _ c ↦
    RationalComodule.finite_hom_finite_source Z.coaction
      (IntegralDatum.OrientedFibre.finite_types Z.coaction F) V c
  have hadm := N.compactAdmissible_induction P.preservesBracket (S.character ν)
    (S.compact_trivial ν) Z hZ hspan'
  have ha : FiniteTypeMultiplicities
      ((N.parameterFunctor (S.character ν) P.preservesBracket).obj Z).coaction :=
    fun n c _ ↦ hadm (Fin n → ℂ) c
  have hc := Representations.harishChandra_of_simple_subquotient hs h₀ ha
  let Y : HC.{0} ρP.pair := ⟨J₀,J₀.isHC_iff.mpr hc⟩
  obtain ⟨V,i,q,hi,hq⟩ := h₀
  obtain ⟨J,hJ,hS,hsub,hocc⟩ := SectionThree.ordinary_constituent_family
    (P := P.pairCoordinates) (R := ρP) K N P.preservesBracket Z S ν ξ hspan' hi'
    (IntegralDatum.OrientedFibre.finite_types Z.coaction F) δ hm Y
    ((inCoordinates_simple ρP Y).mpr hs)
    ⟨V,i,q,GK.mono_of_injective i hi,GK.epi_of_surjective q hq⟩ ho
  refine ⟨fun t ↦ inCoordinates ρP (J t), congrArg (inCoordinates ρP) hJ,
    fun t ↦ (inCoordinates_simple ρP (J t)).mp (hS t), fun t ↦ inCoordinates_hc ρP (J t),
    ?_, hocc⟩
  intro t
  obtain ⟨V,i,q,hi,hq⟩ := hsub t
  exact ⟨V,i,q,GK.injective i,GK.surjective q⟩

end ClassicalFPP.SectionSix
