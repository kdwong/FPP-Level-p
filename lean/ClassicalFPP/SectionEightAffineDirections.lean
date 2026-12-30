import ClassicalFPP.SectionEightInducingCoordinates

/-! The dependence of evaluation on the split parameter for a family of Lie algebra elements. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining


local notation "A₀" => C.inducingDifferential hd T hδ t 0
local notation "d₀" y:arg => direction (C.axialDirection hd) (fun j ↦ ((y : I → ℝ) j : ℂ))

theorem inducing_affine (Y : 𝔤) (Z : P.k) (hy : Y - Z.val ∈ q) :
    C.inducingDifferential hd T hδ t x ⟨_,hy⟩ =
      (A₀) ⟨_,hy⟩ + tracePair L (d₀ x) Y := by
  have h := C.differentialOn_add hd T hδ t x (Q := q) rfl ⟨_,hy⟩
  rw [C.splitDifferential_apply] at h
  have he : tracePair L (d₀ x) (Y - Z.val) = tracePair L (d₀ x) Y := by
    rw [map_sub,C.direction_compact hd _ Z,sub_zero]
  rw [C.inducing_apply,← h,← he]
  rfl

/-- A simultaneous choice of compact corrections. The scalar at parameter
zero incorporates the compact character and the parabolic half trace. -/
theorem affine_directions {ι : Type*} (b : ι → 𝔤) :
    ∃ (Z : ι → P.k) (c : ι → ℂ) (h : ∀ i, b i - (Z i).val ∈ q),
      ∀ (y : I → ℝ) i, C.inducingDifferential hd T hδ t y ⟨_,h i⟩ =
        c i - C.determinantTrace t (Z i).val + tracePair L (d₀ y) (b i) := by
  have hex (i : ι) : ∃ Z : P.k, b i - Z.val ∈ q := by
    have h : b i ∈ (q).toSubmodule ⊔ P.k.toSubmodule := by rw [T.split_spans hd hδ]; trivial
    obtain ⟨Y,hY,W,hW,he⟩ := Submodule.mem_sup.mp h
    refine ⟨⟨W,hW⟩,?_⟩
    change b i - W ∈ q
    rw [← he,add_sub_cancel_right]
    exact hY
  choose Z h using hex
  refine ⟨Z,fun i ↦ (A₀) ⟨_,h i⟩ + C.determinantTrace t (Z i).val,h,?_⟩
  intro y i
  rw [add_sub_cancel_right]
  exact C.inducing_affine hd T hδ t y _ _ _

end ClassicalFPP.SectionEight.StarCoordinates
