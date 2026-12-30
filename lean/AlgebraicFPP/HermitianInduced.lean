import AlgebraicFPP.HermitianRealOrdinary
import AlgebraicFPP.OrdinaryTemperedForm

/-! The Hermitian criterion for constituents of ordinary induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open Langlands.HarishChandra ClassicalFPP.ABPTV ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

variable (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
  (K : CompactRealization A₀) (X : HC.{0} ρX.pair)

local notation "U" => J.data.ordinaryFrom Z (-ν)
local notation "S" => J.data.ordinaryFrom Z ν
local notation "V" => ABPTV.inCoordinates (P := P.pairCoordinates) ρX X
local notation "θK" => cartanEquivariant_of_connected (P := P) C.ambientConnected

include K in
/-- Suppose that the inducing Harish-Chandra module has a positive
Hermitian form invariant under its real Levi algebra. For a simple
constituent with a type of inducing multiplicity one, an intertwiner
to the Cartan twist of the opposite parameter which is nonzero on
that type gives the Hermitian criterion, including on the walls. -/
theorem hermitian_iff_of_inducing_form (hs : Simple X)
    (hZ : Z.IsHarishChandra) (hx : Representations.IsSubquotient (V) (S))
    (δ : CompactType A₀) (ho : δ.Occurs (V).coaction)
    (hm : CartanPair.InducingMultiplicityOne J.leviPair
      J.data.outer.parabolicData.compact.coordinate Z δ.action)
    (op : (S) ⟶ twisted (θK) (U))
    (hn : letI := δ.action; letI := (S).coaction
      ∃ (a : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) (S).V)
        (t : Fin δ.dim → ℂ), Representations.linearMap op (a t) ≠ 0)
    (hν : ∀ (H : G.splitSpace) (Y : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] Y → (ν H).im = 0)
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ (u : G.levi) (Y : g₀), u.val = (1 : ℂ) ⊗ₜ[ℝ] Y → ∀ v w,
      b (Z.action u v) w + b v (Z.action u w) = 0)
    (hbs : b.IsSymm) (hpos : ∀ v ≠ 0, 0 < (b v v).re) :
    IsIsomorphicToCartanTwist (P := P) ρX X ↔ IsHermitian (P := P) ρX X := by
  have ha : Z.CompactAdmissible := by
    intro W _ _ _ c
    exact Z.finite_compactHom hZ W c
  exact J.hermitian_iff_of_real_ordinary_data Z ν K X hs ha hx δ ho hm op hn hν
    (J.hasPositiveEvaluationForm_of_levi Z b hskew K hbs hpos)

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
