import AlgebraicFPP.Symplectic.QuaternionicExchangeGeometry
import ClassicalFPP.RootGradingTransportComplex

/-! Positive compact roots and highest weights after a full permutation of the axes. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
local notation "B[" r "," t "]" => originalQuaternionicCompactCartanBasis r t
local notation "W[" r "," t "]" => Module.Dual ℂ (originalQuaternionicCompactCartan r t)
open WithConv ClassicalFPP.RationalComodule
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance

variable {p q r t : ℕ}

open ClassicalFPP.SectionTen

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "G[" r "," t "]" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))
local notation "A[" r "," t "]" => ℂ ⊗[ℝ] K[r,t]
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {b : Bool}

namespace AxisIsomorphism

variable (d : AxisIsomorphism e) (he : RowAxes b e) (hs : Function.Surjective e)
local notation "bij" => (show Function.Bijective e from ⟨he.injective,hs⟩)
local notation "φ" => d.coordinate.toBialgHom.toCoalgHom
local notation "changeType" => corestrictCompactType (φ) d.coordinate.injective


include he hs in
theorem positive :
    (positiveRootSubalgebra (D[r,t]).h (D[r,t]).positiveElement).map
      d.full.compactLie.toLieHom =
    positiveRootSubalgebra (D[p,q]).h (D[p,q]).positiveElement := by
  obtain ⟨a,ha⟩ := LowerAxes.exists_positive_rows p q
  let X := LowerAxes.compact_diagonal (a ∘ e)
  let Y := LowerAxes.compact_diagonal a
  let F := d.full.compactLie
  have hm := d.map_cartan (bij)
  have ht : (F.ofSubalgebras (D[r,t]).h (D[p,q]).h hm) X = Y :=
    Subtype.ext ((d.on_cartan (bij) X).trans (congrArg Subtype.val (diagonal (bij) a)))
  have hp : positiveRootSubalgebra (D[r,t]).h X =
      positiveRootSubalgebra (D[r,t]).h (D[r,t]).positiveElement :=
    LowerAxes.compact_diagonal_positive (ha.select he)
  have hq : positiveRootSubalgebra (D[p,q]).h Y =
      positiveRootSubalgebra (D[p,q]).h (D[p,q]).positiveElement :=
    LowerAxes.compact_diagonal_positive ha
  rw [← hp,← hq]
  apply LieSubalgebra.toSubmodule_injective
  change (positiveRootSubalgebra (D[r,t]).h X).toSubmodule.map F.toLinearEquiv.toLinearMap =
    (positiveRootSubalgebra (D[p,q]).h Y).toSubmodule
  have hk := gradedRootSum_map_of_complex_lieEquiv F (D[r,t]).h (D[p,q]).h hm X
    (fun v ↦ 0 < v)
  rw [ht] at hk
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact hk

include he hs in
theorem highest (τ : CompactType K[p,q]) {μ : W[p,q]} {ν : W[r,t]}
    (hr : Restricts e μ ν) :
    (D[r,t]).IsHighestWeight (changeType τ) ν ↔ (D[p,q]).IsHighestWeight τ μ := by
  have hw : μ.comp (cartan (bij)).toLinearMap = ν := by
    apply (B[r,t]).ext
    intro i
    change μ (cartan (bij) (B[r,t] i)) = ν (B[r,t] i)
    rw [cartan_axis,hr i]
  exact d.full.pull_highest (D[p,q]) (D[r,t]) (cartan (bij))
    (d.on_cartan (bij)) (d.positive he hs) τ μ ν (fun T ↦ LinearMap.congr_fun hw T)

end AxisIsomorphism
end ClassicalFPP.SectionFive
