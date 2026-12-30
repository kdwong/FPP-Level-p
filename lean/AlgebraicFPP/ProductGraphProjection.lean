import AlgebraicFPP.Symplectic.PairAntiStable
import ClassicalFPP.ProductCoordinateTangentEquiv

/-! Real tangent projections of a compact product and uniqueness of
the lift to the graph of a matrix representation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule
open ABPTV Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable (A B : Type) [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
local notation "C" => ℂ ⊗[ℝ] A
local notation "E" => ℂ ⊗[ℝ] B
local notation "W" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (C)
local notation "𝔨₂" => AlgebraicGroupLieAlgebra ℂ (E)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (W)
local notation "r₁" => productCoordinateInl A B
local notation "r₂" => productCoordinateInr A B
local notation "π₁" => coordinateTangentMap (A := C) (B := W) (r₁)
local notation "π₂" => coordinateTangentMap (A := E) (B := W) (r₂)
local notation "κ₁" => (CoordinateConjugation.complexification A).tangent
local notation "κ₂" => (CoordinateConjugation.complexification B).tangent
local notation "κ" => (CoordinateConjugation.complexification (A ⊗[ℝ] B)).tangent

abbrev firstPull : A →ₐc[ℝ] (A ⊗[ℝ] B) :=
  (Bialgebra.TensorProduct.map (BialgHom.id ℝ A) (Bialgebra.unitBialgHom ℝ B)).comp
      (Bialgebra.TensorProduct.rid ℝ ℝ A).symm.toBialgHom

abbrev secondPull : B →ₐc[ℝ] (A ⊗[ℝ] B) :=
  (Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom ℝ A) (BialgHom.id ℝ B)).comp
      (Bialgebra.TensorProduct.lid ℝ B).symm.toBialgHom

theorem real_map_tangent (r : A →ₐc[ℝ] B) (X : 𝔨₂) :
    let f := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r
    coordinateTangentMap (A := C) (B := E) f ((κ₂) X) = (κ₁) (coordinateTangentMap f X) := by
  let f := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r
  refine PairAntiEquiv.tangent_real (B := C) (D := E)
    (γ := CoordinateConjugation.complexification A) (δ := CoordinateConjugation.complexification B)
    (r := f) ?_ X
  intro b
  induction b using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    change (CoordinateConjugation.complexification B).equiv (z ⊗ₜ[ℝ] r x) =
      f ((CoordinateConjugation.complexification A).equiv (z ⊗ₜ[ℝ] x))
    rw [CoordinateConjugation.complexification_tmul,CoordinateConjugation.complexification_tmul]
    rfl

theorem tangent_inl_real (X : 𝔨) :
    (π₁) ((κ) X) = (κ₁) ((π₁) X) :=
  real_map_tangent A (A ⊗[ℝ] B) (firstPull A B) X

theorem tangent_inr_real (X : 𝔨) :
    (π₂) ((κ) X) = (κ₂) ((π₂) X) :=
  real_map_tangent B (A ⊗[ℝ] B) (secondPull A B) X

theorem product_graph_unique {Y : Type} (f : (𝔨₁) → Y) (g : (𝔨₂) → Y)
    (hg : Function.Bijective g) (S : Set (𝔨))
    (hs : ∀ X, X ∈ S ↔ g ((π₂) X) = f ((π₁) X)) (t : 𝔨₁) :
    ∃! D, D ∈ S ∧ (π₁) D = t := by
  let e := productCoordinateTangentEquiv A B
  obtain ⟨z,hz⟩ := hg.2 (f t)
  let D := e.symm (t,z)
  have h : e D = (t,z) := e.apply_symm_apply _
  have ht : (π₁) D = t := congrArg Prod.fst h
  have hu : (π₂) D = z := congrArg Prod.snd h
  refine ⟨D,⟨(hs _).mpr (by rw [ht,hu,hz]),ht⟩,?_⟩
  rintro X ⟨hX,hXt⟩
  apply e.injective
  exact Eq.trans (show e X = (t,z) by
    refine Prod.ext hXt (hg.1 ?_)
    exact ((hs X).mp hX).trans ((congrArg f hXt).trans hz.symm)) h.symm

end ClassicalFPP.CompactFactor
