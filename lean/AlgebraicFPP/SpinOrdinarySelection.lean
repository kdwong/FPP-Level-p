import AlgebraicFPP.SpinOrdinaryLifted
import AlgebraicFPP.CompactRayChoice

/-! Choice of a constituent with the prescribed compact type along
the ordinary line in Lemma 7.1. -/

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

/-- The initial constituent and the compact geometry suffice to
choose the entire family of constituents. The assertions about the
standard intertwiners and the exceptional opposition remain explicit. -/
theorem OrdinaryLineData.of_initial
    {B l a₀ : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup a₀] [Module ℂ a₀] {M : GKCoordinates B l} [M.Presentation]
    (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
    (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K]
    (S : OrdinaryInduction.SplitData N a₀) (ν ξ : Dual ℂ a₀)
    (hP : P.AdjointDefinedOverReal)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hproj : Function.Surjective N.parabolicData.projection)
    (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : N.parabolicData.parabolic, ζ x.val = ξ (S.projection x))
    (hC : SpinLineCriterion N Z K S ν ξ hP ζ d I μ allowed)
    (hZ : finrank ℂ Z.V = 1) (W : InducingWeight N Z S ν ξ)
    (hX : Simple X)
    (hsub : Representations.IsSubquotient (ABPTV.inCoordinates ρP X)
      (ordinaryRay N Z (splitLine N S ν ξ) origin))
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (R : OrdinarySpinFrame N K.complexPoints d I ζ μ allowed)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (hstd : SpinRayExchanges (P := P) K x I ε δ d X μ allowed
      (ordinaryRay N Z (splitLine N S ν ξ))) :
    OrdinaryLineData (P := P) X μ ε δ d x I allowed := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  have hμ := SectionSix.occurs_in_source K.complexPoints K.separating K.regular μ hsub ho
  obtain ⟨C,_,F,_⟩ := ordinary_compact_action N Z K.complexPoints hP K.separating hspan hinter
    (splitLine N S ν ξ) (fun t ↦ S.compact_trivial _) ζ hr hk (by
      intro t y
      simp only [splitLine, S.differential, hζ, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, zero_mul, add_zero, add_sub_cancel_left])
  letI : FiniteDimensional ℂ Z.V := Module.finite_of_finrank_pos (by rw [hZ]; norm_num)
  letI : Module.Finite ℂ C.F := Module.Finite.of_injective F.toLinearMap F.injective
  obtain ⟨J,hJ,hs,hq,hτ⟩ := C.select_constituents K.separating μ hμ X hX hsub ho
  exact .of_frame N Z K S ν ξ J hJ hP hspan hinter hproj ζ hr hk hζ hC hZ W
    hs hq hτ R hd hI hstd

end ClassicalFPP.SectionSeven
