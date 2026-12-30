import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicLowerSites
import ClassicalFPP.SectionFiveLeviFactors
import ClassicalFPP.SectionFiveQuaternionicShiftedWeight
import ClassicalFPP.CompactChamberHalfSum

/-! Weights and the compact half-sum on the zero block of a graded Levi. -/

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

namespace LowerAxes
attribute [local instance 100] LieRing.ofAssociativeRing
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}

/-- Extend a weight on a coordinate factor, retaining every other entry. -/
theorem replace_weight (he : Function.Injective e) (ξ : W[p,q]) (ν : W[r,t]) :
    ∃ ζ : W[p,q], Restricts e ζ ν ∧ Supported e (ζ - ξ) := by
  let w := Function.extend e (fun i ↦ ν (B[r,t] i)) (fun i ↦ ξ (B[p,q] i))
  let ζ := originalQuaternionicCoordinateWeight p q w
  have hζ (i) : ζ (B[p,q] i) = w i :=
    congrFun (originalQuaternionicCoordinateWeight_coordinates p q w) i
  refine ⟨ζ,fun i ↦ (hζ _).trans (he.extend_apply _ _ i),?_⟩
  intro i hi
  rw [LinearMap.sub_apply,hζ]
  exact sub_eq_zero.mpr (Function.extend_apply' (f := e) _ _ i hi)

theorem weight_square (ξ : W[p,q]) :
    (D[p,q]).weightForm ξ ξ =
      ∑ i, (star (ξ (B[p,q] i)) * ξ (B[p,q] i)).re := by
  change originalQuaternionicCompactCoordinateForm p q ξ ξ = _
  rw [originalQuaternionicCompactCoordinateForm_apply]
  rw [dotProduct,Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem sum_change {I J : Type} [Fintype I] [Fintype J]
    (e : I → J) (he : Function.Injective e) (f : ℂ → ℝ)
    (a b : I → ℂ) (u v : J → ℂ)
    (ha : ∀ i, u (e i) = a i) (hb : ∀ i, v (e i) = b i)
    (h : ∀ j ∉ Set.range e, v j = u j) :
    (∑ i, f (b i)) - (∑ i, f (a i)) = (∑ j, f (v j)) - (∑ j, f (u j)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro j hj
    rw [h j hj, sub_self]
  · intro i
    rw [ha i, hb i]

/-- Comparing two weights that agree off the chosen factor amounts
to comparing their squared norms on that factor. -/
theorem square_difference (he : Function.Injective e)
    {ξ ζ : W[p,q]} {μ ν : W[r,t]} (hx : Restricts e ξ μ) (hy : Restricts e ζ ν)
    (hs : Supported e (ζ - ξ)) :
    (D[r,t]).weightForm ν ν - (D[r,t]).weightForm μ μ =
    (D[p,q]).weightForm ζ ζ - (D[p,q]).weightForm ξ ξ := by
  exact (congrArg₂ (fun a b : ℝ ↦ a - b) (weight_square ν) (weight_square μ)).trans
    ((sum_change e he (fun z ↦ (star z * z).re)
      (fun i ↦ μ (B[r,t] i)) (fun i ↦ ν (B[r,t] i))
      (fun i ↦ ξ (B[p,q] i)) (fun i ↦ ζ (B[p,q] i))
      hx hy (fun i hi ↦ sub_eq_zero.mp (hs i hi))).trans
      (congrArg₂ (fun a b : ℝ ↦ a - b) (weight_square ζ) (weight_square ξ)).symm)

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)

/-- A Cartan vector on a zero axis is a commutator in the Levi.
The nilradical half-sum, being a character, vanishes on it. -/
theorem rhoU_zero (i : Fin p ⊕ Fin q)
    (hi : let a := originalQuaternionicCompactCartanCoordinates p q C.compactGrading
      Sum.elim a.1 a.2 i = 0) :
    Q.rhoU (C.includeCompact (B[p,q] i)) = 0 := by
  obtain ⟨x,y,hx,hy,hxy⟩ := quaternionic_zero_coordinate_bracket C i hi
  let X : Q.l := ⟨x,hx⟩
  let Y : Q.l := ⟨y,hy⟩
  have he : LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact (B[p,q] i)) =
      ⁅X,Y⁆ := Subtype.ext ((C.include_eq _).trans
        (congrArg (P[p,q]).k.incl hxy.symm))
  rw [← Q.leviRhoUCharacter_restrict,he,LieHom.map_lie,Ring.lie_def,mul_comm,sub_self]

variable {α : Weight p} {β : Weight q} {γ : Weight r} {η : Weight t}
local notation "ω" => originalQuaternionicRowWeight p q α β
local notation "ω₁" => originalQuaternionicRowWeight r t γ η

/-- The compact weight shifted by twice the compact Levi half-sum
restricts to the shifted weight of the smaller symplectic pair. -/
theorem shifted_restrict {ξ : W[p,q]} (hw : (ω) = @Add.add (W[p,q]) inferInstance ξ C.noncompactShift)
    (axes : ∀ i, let a := originalQuaternionicCompactCartanCoordinates p q C.compactGrading
      Sum.elim a.1 a.2 i = 0 ↔ i ∈ Set.range e)
    (hs : siteAt γ η = siteAt α β ∘ e) :
    Restricts e (@Add.add (W[p,q]) inferInstance ξ ((2 : ℕ) • C.leviRhoCompact)) ((ω₁) + 2 • (D[r,t]).rho) := by
  intro i
  have h := LinearMap.congr_fun (C.shifted_compact_weight_eq (ω) ξ hw) (B[p,q] (e i))
  have hz := rhoU_zero C (e i) ((axes _).mpr ⟨i,rfl⟩)
  have hsub (z : ℂ) {w : ℂ} (hw : w = 0) : z - (2 : ℕ) • w = z := by rw [hw, smul_zero, sub_zero]
  have eval {u v : ℕ} (a : Weight u) (b : Weight v) (k : Fin u ⊕ Fin v) :
      (originalQuaternionicRowWeight u v a b + 2 • (D[u,v]).rho) (B[u,v] k) =
        (siteAt a b k : ℂ) :=
    (LinearMap.congr_fun (originalQuaternionicRowWeight_add_two_rho u v a b) _).trans
      (congrFun (originalQuaternionicCoordinateWeight_coordinates u v
        (fun j ↦ (quaternionicSiteCoordinates a b j : ℂ))) k)
  exact h.trans ((hsub _ hz).trans ((eval α β (e i)).trans
    ((congrArg (fun a : ℕ ↦ (a : ℂ)) (congrFun hs i).symm).trans (eval γ η i).symm)))

end LowerAxes
end ClassicalFPP.SectionFive
