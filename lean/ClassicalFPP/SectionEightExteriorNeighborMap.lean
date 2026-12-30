import ClassicalFPP.SectionEightExteriorBlockSimple
import AlgebraicFPP.CharacterNeighborDifferential
import AlgebraicFPP.CompactCentralWeight

/-! Recovery of a twisted exterior square from the highest weight of a neighboring compact type. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Alt" => alternating (Fin n)
local notation "H₀" => ((C.scalarElement : P.k) : 𝔤)

open ABPTV RationalComodule
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  {μ τ : CompactType A} (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ)
  (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hb : ∀ (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) v,
    b (atPoint p μ.action v) = p (η : ℂ ⊗[ℝ] A) * b v)
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "I" => Index r δ
open ABPTV RationalComodule

include hA hK hb in
theorem exterior_neighbor_map (ε : ℝ) (hs : ε = 1 ∨ ε = -1) (hn : D.IsNeighbor μ τ)
    {ν : Module.Dual ℂ D.h} (hτ : D.IsHighestWeight τ ν)
    (hν : ν C.scalarElement - tangentFunctional (A₁)
      (P.compactTangentEquiv C.scalarElement.val) (η:A₁) = (ε:ℂ)*2) :
    ∃ e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] alternating I,
      ∀ (p : (A₁) →ₐ[ℂ] ℂ) v, C.exteriorDirection hd ε (e (atPoint p τ.action v)) =
        p (η:A₁) • atPoint p P.adjoint (C.exteriorDirection hd ε (e v)) := by
  obtain ⟨f,hi,hp,hf⟩ := character_neighbor_map D b η hb hn
  have hdif := character_neighbor_differential (P := P) (τ := τ) η hA f hf
  have hc (Y : P.k) : ⁅C.scalarElement.val,Y⁆ = 0 :=
    Subtype.ext (C.scalarElement_central Y)
  have hw := compact_central_weight hA hK hτ C.scalarElement hc
  have he : LinearMap.range (C.exteriorDirection hd ε) = LinearMap.range f := by
    apply C.exteriorDirection_eq_of_stable hd ε hs
    · rintro _ ⟨v,rfl⟩
      exact hp v
    · rintro Y _ ⟨v,rfl⟩
      let a := tangentFunctional (A₁) (P.compactTangentEquiv Y) (η:A₁)
      refine ⟨P.compactRationalAction τ.action Y v - a • v,?_⟩
      rw [map_sub,map_smul,hdif,add_sub_cancel_right]
    · rintro _ ⟨v,rfl⟩
      have h := hdif C.scalarElement.val v
      rw [hw,map_smul] at h
      rw [← hν,sub_smul,h,add_sub_cancel_right]
    letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
    obtain ⟨v,hv⟩ := exists_ne (0 : Fin τ.dim → ℂ)
    exact ⟨f v,⟨v,rfl⟩,fun h ↦ hv (hi (h.trans (map_zero f).symm))⟩
  let L := LinearEquiv.ofInjective (C.exteriorDirection hd ε) (C.exteriorDirection_injective hd ε)
  let a := (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ he.symm)
  let e := a.trans L.symm
  have he' (v) : C.exteriorDirection hd ε (e v) = f v :=
    congrArg Subtype.val (L.apply_symm_apply (a v))
  refine ⟨e,?_⟩
  intro p v
  rw [he',he',hf]

end ClassicalFPP.SectionEight.StarCoordinates
