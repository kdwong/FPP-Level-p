import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CompactFactorDifferential
import AlgebraicFPP.Symplectic.QuaternionicRowChamber
import AlgebraicFPP.Symplectic.CartanFactorBasis
import ClassicalFPP.SectionFiveLeviFactors

/-! Coordinates of the compact Cartan in a product Levi. -/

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

open ClassicalFPP.SectionThree.CompactFactors
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private theorem project_compact_basis {I J E F : Type} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {A₁ A₂ B : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
    [CommRing B] [HopfAlgebra ℂ B] (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
    (v : Module.Basis I ℂ E) (w : Module.Basis J ℂ F) (e : J → I)
    (f : E →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B)
    (g : F →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) (he : Function.Injective e)
    (hr : ∀ i, first φ (f (v (e i))) = g (w i))
    (ho : ∀ i, second φ (f (v (e i))) = 0)
    (hx : ∀ i ∉ Set.range e, first φ (f (v i)) = 0)
    (H : E) (H₁ : F) (hh : ∀ i, v.repr H (e i) = w.repr H₁ i) :
    first φ (f H) = g H₁ ∧ ∃ T, first φ (f T) = first φ (f H) ∧ second φ (f T) = 0 :=
  project_basis v w e f g (first φ).toLinearMap (second φ).toLinearMap he hr ho hx H H₁ hh

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)
  {b : Bool} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}

local notation "ι" => (compactTangentEquiv (P[r,t])).symm
local notation "T₀" => AlgebraicGroupLieAlgebra ℂ B

/-- The tangent projections retain the chosen axes on the first factor
and kill these axes on the second. This condition involves only the
Cartan basis and the morphisms of the compact groups. -/
structure FactorAxes (e : Fin r ⊕ Fin t → Fin p ⊕ Fin q)
    (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (K[r,t] ⊗[ℝ] A))) : Prop where
  retained : ∀ i, first φ (C.tangent (B[p,q] (e i))) = (ι) (B[r,t] i).val
  other : ∀ i, second φ (C.tangent (B[p,q] (e i))) = 0
  exterior : ∀ i ∉ Set.range e, first φ (C.tangent (B[p,q] i)) = 0

namespace LowerAxes

/-- Simultaneous regular Cartan elements for the two compact chambers,
with the second component of the lifted smaller element equal to zero. -/
theorem common_grading (he : RowAxes b e)
    (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (K[r,t] ⊗[ℝ] A))) (h : FactorAxes (A := A) C e φ) :
    ∃ (H : (D[p,q]).h) (H₁ : (D[r,t]).h) (T : (D[p,q]).h),
      positiveRootSubalgebra (D[p,q]).h H =
        positiveRootSubalgebra (D[p,q]).h (D[p,q]).positiveElement ∧
      positiveRootSubalgebra (D[r,t]).h H₁ =
        positiveRootSubalgebra (D[r,t]).h (D[r,t]).positiveElement ∧
      first φ (C.tangent H) = (ι) H₁.val ∧
      first φ (C.tangent T) = first φ (C.tangent H) ∧ second φ (C.tangent T) = 0 := by
  obtain ⟨a,ha⟩ := exists_positive_rows p q
  let s := (ι).toLieHom.toLinearMap.comp (D[r,t]).h.incl.toLinearMap
  obtain ⟨hH,T,ht,hs⟩ := project_compact_basis (A₁ := K[r,t]) (A₂ := A) φ
    (B[p,q]) (B[r,t]) e C.tangent s he.injective
    h.retained h.other h.exterior (compact_diagonal a) (compact_diagonal (a ∘ e))
      (fun i ↦ (compact_diagonal_coordinates a (e i)).trans
        (compact_diagonal_coordinates (a ∘ e) i).symm)
  exact ⟨compact_diagonal a,compact_diagonal (a ∘ e),T,compact_diagonal_positive ha,
    compact_diagonal_positive (ha.select he),hH,ht,hs⟩

end LowerAxes
end ClassicalFPP.SectionFive
