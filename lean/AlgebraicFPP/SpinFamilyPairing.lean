import AlgebraicFPP.SpinOrdinaryFamily
import AlgebraicFPP.CartanTwistGroups

/-! The Hermitian criterion in the ordinary spin family of Section 7. -/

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

/-- The compact group in the ordinary family supplies the separating
real points in Theorem 2.4. The pairing hypothesis concerns only simple
Harish-Chandra modules of real infinitesimal character. -/
theorem OrdinarySpinRows.family_of_pairing
    (hP : P.AdjointDefinedOverReal)
    (hc : ABPTV.CompactRealFormPairingStatement (R := ρP) P)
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
  exact OrdinarySpinRows.family N Z K S ν ξ J hP (K.hermitianCriterion hP hc)
    hspan hinter hproj ζ hr hk hζ hZ W hs hsub ho hd hI R

end ClassicalFPP.SectionSeven
