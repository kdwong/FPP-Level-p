import ClassicalFPP.SectionSevenCompactTensor
import ClassicalFPP.SectionSevenRationalHighest
import ClassicalFPP.RationalTangent

/-! The vector criterion for the genuine compact types, with the
rational adjoint action on the noncompact summand. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2850
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)

local notation "K" => P.k
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "pos" => positiveRootSubalgebra D.h D.positiveElement

local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

theorem noncompact_differential (Y : K) :
    letI := P.adjoint
    ∀ x : D.noncompact,
      (P.compactRationalAction D.noncompact.instComodule Y x : 𝔤) = ⁅(Y : 𝔤), (x : 𝔤)⁆ := by
  let _ := P.adjoint
  let _ := D.noncompact.instComodule
  intro x
  have he := differential_natural (P.compactTangentEquiv Y) D.noncompact.subtype x
  rw [P.adjoint_differential, P.compactTangentEquiv_inclusion] at he
  exact he.symm

theorem compact_neighbor_of_tests
    (hA : AlgebraicPointsSeparate (A))
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (μ : CompactType A₀) {χ ν : Module.Dual ℂ D.h} (hμ : D.IsHighestWeight μ χ)
    (weight : ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ Y : D.h, ⁅((Y : K) : 𝔤),u⁆ = ν Y • u)
    (tests : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      ∀ m : ℕ, χ (D.coroot α) = (m : ℂ) → ∃ Y : D.h,
        ∀ (t : ℂ) (w : 𝔤), w ∈ P.p → w ≠ 0 → ⁅((Y : K) : 𝔤),w⁆ = t • w →
          t.re < (ν Y + ((m : ℂ) + 1) * α.1 Y).re) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ (χ + ν) ∧ D.IsNeighbor μ τ := by
  let _ := P.adjoint
  let _ := μ.action
  let _ := D.noncompact.instComodule
  let M := Fin μ.dim → ℂ
  let E := ↥D.noncompact
  let f := P.compactRationalAction μ.action
  let d := P.compactRationalAction D.noncompact.instComodule
  let _ : LieRingModule P.k M := LieRingModule.compLieHom _ f
  let _ : LieModule ℂ P.k M := LieModule.compLieHom _ f
  let _ : LieRingModule P.k E := LieRingModule.compLieHom _ d
  let _ : LieModule ℂ P.k E := LieModule.compLieHom _ d
  obtain ⟨v,hv,hY,hX⟩ := hμ
  have hv' : IsHighestWeightVector D.h (pos) χ v :=
    ⟨hv,(LieModule.mem_weightSpace _ _).mpr hY,fun X h ↦ hX ⟨X,h⟩⟩
  obtain ⟨x,hx,hn,hw⟩ := weight
  have hx' : x ∈ D.noncompact.toSubmodule := by rw [D.noncompact_carrier]; exact hx
  let u : E := ⟨x,hx'⟩
  have hu : u ≠ 0 := fun h ↦ hn (congrArg Subtype.val h)
  have hw' (Y : D.h) : ⁅(Y : K),u⁆ = ν Y • u :=
    Subtype.ext ((noncompact_differential D Y u).trans (hw Y))
  have hb : CartanTests D χ ν E := by
    intro α ha m hm
    obtain ⟨Y,hY⟩ := tests α ha m hm
    refine ⟨Y,fun t w hn he ↦ hY t w ?_ (fun h ↦ hn (Subtype.ext h)) ?_⟩
    · rw [← D.noncompact_carrier]
      exact w.property
    exact (noncompact_differential D Y w).symm.trans (congrArg Subtype.val he)
  obtain ⟨t,ht⟩ := compact_highest_tensor_of_tests D hv' hu hw' hb
  let c := TauCeti.Comodule.tensor ℂ (A) (Fin μ.dim → ℂ) D.noncompact
  have hc (Y : K) (z : M ⊗[ℂ] E) : P.compactRationalAction c Y z = ⁅Y,z⁆ := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, lie_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.LieModule.lie_tmul_right]
      exact differential_tensor (P.compactTangentEquiv Y) x y
  exact rational_highest D hA hconn c hc ht

theorem compact_neighbor
    (hA : AlgebraicPointsSeparate (A))
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (μ : CompactType A₀) {χ ν : Module.Dual ℂ D.h} (hμ : D.IsHighestWeight μ χ)
    (weight : ∃ u : 𝔤, u ∈ P.p ∧ u ≠ 0 ∧ ∀ Y : D.h, ⁅((Y : K) : 𝔤),u⁆ = ν Y • u)
    (bounds : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
      0 ≤ ((χ + ν) (D.coroot α)).re ∧
      ∀ (t : ℂ) (w : 𝔤), w ∈ P.p → w ≠ 0 → ⁅((D.coroot α : K) : 𝔤),w⁆ = t • w →
        t.re < (χ (D.coroot α)).re + 2) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ (χ + ν) ∧ D.IsNeighbor μ τ := by
  apply compact_neighbor_of_tests D hA hconn μ hμ weight
  intro α ha m hm
  obtain ⟨h₁,h₂⟩ := bounds α ha
  refine ⟨D.coroot α,fun t w hp hw he ↦ ?_⟩
  have h := h₂ _ _ hp hw he
  rw [D.coroot_normalized]
  norm_num [hm,Complex.mul_re] at h₁ h ⊢
  linarith

end ClassicalFPP.SectionSeven
