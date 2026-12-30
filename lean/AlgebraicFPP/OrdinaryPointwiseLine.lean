import AlgebraicFPP.PointwiseCriterion
import AlgebraicFPP.CartanTwistGroups
import AlgebraicFPP.RealLineCoefficients
import AlgebraicFPP.RealStandardPairing
import ClassicalFPP.SectionSevenRank
import ClassicalFPP.SectionSixOrdinaryFrame
import ClassicalFPP.SectionSixOrdinaryAction

/-! Pointwise Hermitian criterion on an ordinary line, including its singular constituents. -/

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
/-- On a real line with unitary scalar coefficient, the ordinary
exchange operators and the inducing multiplicity suffice at every
point of the line. -/
theorem hermitianCriterionOnLine_of_multiplicity
    [FiniteDimensional ℂ Z.V]
    (hP : P.AdjointDefinedOverReal)
    (Y : g₀) (hy : P.theta Y = -Y)
    (hq : (p) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (hinter : ∀ U : p, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hproj : Function.Surjective N.parabolicData.projection)
    (hl : ∀ U, LinearMap.trace ℂ l (LieAlgebra.ad ℂ l U) = 0)
    (hν : ∀ (U : p) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W → (ν (S.projection U)).im = 0)
    (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (hz : ∀ (U : p) (W : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] W →
      ∃ z : ℂ, conj z + z = 0 ∧ ∀ v, Z.action (N.parabolicData.projection U) v = z • v)
    {h : CartanEquivariant P} (he : N.HasRegularExchange Z S h Y hy hq)
    (hs : ∀ t, Simple (J t))
    (hsub : ∀ t, Representations.IsSubquotient ((J₀) t) ((ray₀) t))
    (ho : ∀ t, μ.Occurs ((J₀) t).coaction)
    (hm : CartanPair.InducingMultiplicityOne M (r₀) Z μ.action) :
    ∀ t, HermitianCriterionAt (P := P) hP ((J₀) t) := by
  obtain ⟨b, hb, hp, hb'⟩ := NormalizedData.exists_parabolic_form_of_imaginary_scalars Z N K hz
  have hZ := Z.compactAdmissible_of_finite_space
  intro t
  let νₜ := ν + (t.val : ℂ) • ξ
  have hc := N.compactRealFormPairing_of_split_induction Z K S νₜ hP h Y hy hq
    hinter hproj hl (N.real_split_line S ν ξ hν ζ hr hζ t.val) hZ b hb hp hb' he
    (J t) (hs t) (hsub t) μ (ho t) hm
  exact (hermitianCriterionAt_iff (P := P) hP K.real_separating (J t)).mpr
    (ABPTV.cartanTwist_iff_hermitian_of_pairing (P := P) (J t) hP K.real_separating (hs t) hc)

end ClassicalFPP.SectionSeven
