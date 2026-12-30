import AlgebraicFPP.SpinPointwiseLine
import AlgebraicFPP.ShiftedInducingLine

/-! The spin line criterion with the angular part of the coefficient fixed. -/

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

/-- Moving any split character between the coefficient and the
parameter preserves the criterion for the very same constituent.
The signs and the inducing multiplicity are computed on the original
line. The exchange operators are used on the line with real exponent. -/
theorem OrdinarySpinRows.hermitianCriterionOnLine_of_shift
    (τ : PairCharacter M) (hτ : (τ.value : B) = 1)
    (β : Dual ℂ a)
    (hβ : ∀ U, τ.differential (N.parabolicData.projection U) = -β (S.projection U))
    (hP : P.AdjointDefinedOverReal)
    (Y : g₀) (hy : P.theta Y = -Y)
    (hq : (p) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (hinter : ∀ U : p, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hproj : Function.Surjective N.parabolicData.projection)
    (hl : ∀ U, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l U) = 0)
    (hν : ∀ (U : p) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → ((ν + β) (S.projection U)).im = 0)
    (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (hz : ∀ (U : p) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W →
      ∃ z : ℂ, conj z + z = 0 ∧ ∀ v, (pairCharacterTwist τ Z).action (N.parabolicData.projection U) v = z • v)
    {h : CartanEquivariant P} (he : N.HasRegularExchange (pairCharacterTwist τ Z) S h Y hy hq)
    (hs : ∀ t, Simple (J t))
    (hsub : ∀ t, Representations.IsSubquotient ((J₀) t) ((ray₀) t))
    (ho : ∀ t, μ.Occurs ((J₀) t).coaction)
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hZ : finrank ℂ Z.V = 1) (hd : d ≤ 1) (hI : I.Nonempty)
    (R : OrdinarySpinRows N Z K.complexPoints d I ζ μ allowed) :
    ∀ t, HermitianCriterionAt (P := P) hP ((J₀) t) := by
  have hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
    rw [hq]
    exact P.real_parabolic_sup_compact Y hy
  have hm := OrdinarySpinRows.inducingMultiplicityOne N Z K S ν ξ J hP hspan hinter
    ζ hr hk hζ hZ (hsub origin) (ho origin) hd hI R
  have hm' := inducingMultiplicityOne_of_trivial_compact_twist (μ := μ) N Z τ hτ hm
  have hsub' := ordinaryRay_subquotient_of_coefficient_shift N Z S ν ξ J τ hτ β hβ hsub
  letI : FiniteDimensional ℂ (pairCharacterTwist τ Z).V :=
    Module.finite_of_finrank_pos (show 0 < finrank ℂ Z.V by rw [hZ]; norm_num)
  exact hermitianCriterionOnLine_of_multiplicity N (pairCharacterTwist τ Z) K S
    (ν + β) ξ J hP Y hy hq hinter hproj hl hν ζ hr hζ hz he hs hsub' ho hm'

end ClassicalFPP.SectionSeven
