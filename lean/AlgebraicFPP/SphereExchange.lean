import SharedGK.Modules.Basic
import AlgebraicFPP.AngularOppositeGraph
import AlgebraicFPP.SphereParabolic
import AlgebraicFPP.SphereFrameSpectrum
import AlgebraicFPP.SphereOpposite

/-! Actual exchange for ordinary parabolics of orthogonal rank one. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4600
set_option maxHeartbeats 845000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular



attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L)

local notation "q" => N.parabolicData.parabolic

local notation "u" => N.parabolicData.compact.coordinate.toAlgHom

open Sphere Module ABPTV

variable {a ι : Type} [AddCommGroup a] [Module ℂ a] [Fintype ι]
    (D : SplitData N a)

local notation "G" μ:max => N.operatorGraph (D.character μ) Z

/-- Cartan negation of the distinguished boost implies negation of
all the transverse boosts, by the compact rotation identities. -/
theorem negative_boosts (F : OrthogonalFrame ι (g)) (hH : (θ) (F.X none) = - F.X none)
    (hc : ∀ (i j : Option ι), F.J i j ∈ P.k) (i : Option ι) : (θ) (F.X i) = - F.X i := by
  cases i with
  | none => exact hH
  | some i =>
    have h : ⁅F.J none (some i),F.X none⁆ = F.X (some i) := by
      rw [F.rotates]
      simp
    have hj := (SectionSix.cartan_compact_iff_complexTheta_fixed P _).mp (hc none (some i))
    rw [← h,LieEquiv.map_lie,hj,hH,lie_neg]

/-- For an ordinary real parabolic the stated equations on generators
give a regular exchange even with nontrivial transverse rotations. -/
theorem regular_exchange_of_sphere
    (F : OrthogonalFrame ι (g)) (R : ι → ι → End ℂ Z.V) (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
    (hB : AlgebraicPointsSeparate B)
    (h : CartanEquivariant P) (Y : g₀) (hy : P.theta Y = -Y)
    (hq : (q) = nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
    (H : q) (hH : H.val = F.X none) (hY : (1 : ℂ) ⊗ₜ[ℝ] Y = F.X none)
    (hh : Z.action (N.parabolicData.projection H) = 0)
    (hd : N.halfDensity.differential H = (Fintype.card ι : ℂ)/2)
    (hz : D.projection H ≠ 0)
    (hn : ∀ (i : ι), ∃ V : q, V.val = F.X (some i) - F.J none (some i) ∧ ⁅H,V⁆ = V)
    (hm : ∀ (i j : ι), ∃ V : q, V.val = F.J (some i) (some j) ∧
      V ∈ N.parabolicData.parabolicPair.inclusion.range ∧
      Z.action (N.parabolicData.projection V) = R i j)
    (hs : ∀ x : q, x.val ∈ Submodule.span ℂ (sphereGenerators F))
    (hc : ∀ (i j : Option ι), F.J i j ∈ P.k)
    (hr : ∀ (i j : Option ι), complexificationConjugation g₀ (F.J i j) = F.J i j)
    (hk : PreservesRotations (ι := ι) P.pairCoordinates (u) F)
    (c : ℂ) (hb : PlaneActions.FibreRelations R c) :
    N.HasRegularExchange Z D h Y hy hq := by
  have hx : (θ) (F.X none) = - F.X none := by
    rw [← hY]
    exact P.cartan_split_neg Y hy
  have hx' := negative_boosts (P := P) F hx hc
  have hj (i j : Option ι) : (θ) (F.J i j) = F.J i j :=
    (SectionSix.cartan_compact_iff_complexTheta_fixed P _).mp (hc i j)
  obtain ⟨E,he,hw⟩ := simultaneous_sphere_weights (ι := ι) P K hP F hc hr
  have hg := N.sphere_graph Z D F R H hH hh hd hn hm hs
  apply N.regular_exchange_of_graph Z D h Y hy hq hB
  refine GenericChanges.sphere (fun (_ : Module.Dual ℂ a) ↦ (∅ : Set ((g) × End ℂ Z.V))) F R c hb
    (doubleEval (D.projection H)) 0 (doubleEval_ne_zero _ hz) hk
    (fun _ _ _ _ he' ↦ False.elim he') E he hw ?_ ?_
  · intro μ
    rw [add_zero]
    exact hg μ
  · intro μ
    rw [add_zero]
    have hm' := hg (-μ)
    rw [map_neg] at hm'
    exact span_adjoin_opposite (θ).toLinearMap F hx' hj _ R _ hm'

end ClassicalFPP.OrdinaryInduction.NormalizedData
