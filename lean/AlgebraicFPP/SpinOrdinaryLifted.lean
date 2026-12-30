import AlgebraicFPP.SpinRayOperators
import AlgebraicFPP.SpinOrdinaryFrame
import AlgebraicFPP.SpinLineCriterion

/-! Construction of the simultaneous sign character for the inducing line in Lemma 7.1. -/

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
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {a b c d ε δ : ℕ} {α : Weight a} {β : Weight b}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {x : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A} {allowed : CompactType A → Prop}

local notation "𝔤" => ℂ ⊗[ℝ] g₀

theorem OrdinaryLineData.of_frame
    {B l a₀ : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup a₀] [Module ℂ a₀] {M : GKCoordinates B l} [M.Presentation]
    (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
    (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K]
    (S : OrdinaryInduction.SplitData N a₀) (ν ξ : Dual ℂ a₀)
    (J : Ray → HC.{0} ρP.pair) (init : J origin = X)
    (hP : P.AdjointDefinedOverReal)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hproj : Function.Surjective N.parabolicData.projection)
    (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : N.parabolicData.parabolic, ζ x.val = ξ (S.projection x))
    (hC : SpinLineCriterion N Z K S ν ξ hP ζ d I μ allowed)
    (hZ : finrank ℂ Z.V = 1) (W : InducingWeight N Z S ν ξ)
    (hs : ∀ t, Simple (J t))
    (hsub : ∀ t, Representations.IsSubquotient (ABPTV.inCoordinates ρP (J t)) (ordinaryRay N Z (splitLine N S ν ξ) t))
    (ho : ∀ t, μ.Occurs (ABPTV.inCoordinates ρP (J t)).coaction)
    (R : OrdinarySpinFrame N K.complexPoints d I ζ μ allowed)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (hstd : SpinRayExchanges (P := P) K x I ε δ d X μ allowed
      (ordinaryRay N Z (splitLine N S ν ξ))) :
    OrdinaryLineData (P := P) X μ ε δ d x I allowed := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hμ := SectionSix.occurs_in_source K.complexPoints K.separating K.regular μ
    (hsub origin) (ho origin)
  have hR := OrdinarySpinFrame.inducing_rows N Z K.complexPoints hP K.separating hspan hinter
    (splitLine N S ν ξ) (fun t ↦ S.compact_trivial _) ζ hr hk (by
      intro t y
      simp only [splitLine, S.differential, hζ, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, zero_mul, add_zero, add_sub_cancel_left]) hZ hμ R
  have hm := OrdinarySpinRows.ray_multiplicity N Z K S ν ξ J hP hspan hinter
    ζ hr hk hζ hZ (hsub origin) (ho origin) hd hI hR
  obtain ⟨op,ops⟩ := hstd J init hs hsub ho hm
  exact .pointwise N Z K S ν ξ J init hP
    (hC hspan hinter hproj hr hk hζ hZ W J hs hsub ho hR) hspan hinter hproj
    ζ hr hk hζ hZ W hs hsub ho hR op ops

end ClassicalFPP.SectionSeven
