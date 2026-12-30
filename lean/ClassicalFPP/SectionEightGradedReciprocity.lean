import ClassicalFPP.SectionEightPlaneMultiplicity
import ClassicalFPP.SectionEightSplitParabolic
import ClassicalFPP.SectionEightOrdinaryReciprocity

/-! The two evaluation formulas from a single ordinary split grading,
for the compact subgroup and its inverse images in covers. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionFour

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  [R : P.pairCoordinates.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "𝔤" => ℂ ⊗[ℝ] g
open CartanPair Areas RationalComodule WithConv Representation

variable (hd : n = 2*r + δ)
  (hp : N.parabolicData.parabolic = C.splitParabolic hd)
  (hk : ∀ Y : P.k, ⁅C.splitElement hd,Y.val⁆ = 0 →
    Y.val ∈ N.parabolicData.ambientPair.inclusion.range)
  {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hfix : ∀ k, atPoint ((κ k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
    P.adjoint (C.splitElement hd) = C.splitElement hd)
  (hχ : (χ.value : B) = 1)
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)

local notation "S" => CategoryTheory.Functor.obj (N.parameterFunctor χ P.preservesBracket) Z
local notation "ev" => N.parameterEvaluation P.preservesBracket χ Z

include hp hk in
theorem compact_intersection (Y : N.parabolicData.parabolic) (hY : Y.val ∈ P.k) :
    Y ∈ N.parabolicData.parabolicPair.inclusion.range := by
  have hm : Y.val ∈ C.splitParabolic hd := by rw [← hp]; exact Y.property
  obtain ⟨D,hD⟩ := hk ⟨Y.val,hY⟩ ((C.split_compact_iff hd hY).mp hm)
  refine ⟨D,Subtype.ext ?_⟩
  exact (DFunLike.congr_fun N.parabolicData.parabolic_inclusion D).trans hD

include T hp hk hκ hA hχ in
theorem character_evaluation (hδ : δ ≤ 1)
    (hV : Module.finrank ℂ V = 1) (b : V ≃ₗ[ℂ] Z.V)
    (hb : ∀ k v, b (inducingRestriction N κ c k v) = pointRepresentation Z.coaction (κ k) (b v)) :
    letI := c
    letI := (S).coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) V (S).V) = 1 ∧
    ∃ j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) V (S).V, ∀ v, (ev) (j v) = b v := by
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
    rw [hp]
    exact T.split_spans hd hδ
  exact character_reciprocity N κ hκ hA hspan (compact_intersection N hd hp hk)
    χ hχ Z c hV b hb

include T hp hk hκ hA hK hfix hχ in
/-- Evaluation at the identity is the coordinate pairing on the area
forms. No classification of the components of the compact inducing group
is necessary. -/
theorem exterior_evaluation (hδ : δ ≤ 1) (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
    (ψ : K → ℂ) (hψ : ∀ k, ψ k ≠ 0)
    (e : V ≃ₗ[ℂ] alternating (Index r δ)) (b : Z.V ≃ₗ[ℂ] ℂ)
    (he : ∀ k v, C.exteriorDirection hd ε (e (inducingRestriction N κ c k v)) =
      ψ k • atPoint ((κ k).ofConv.comp N.parabolicData.compact.coordinate.toAlgHom)
        P.adjoint (C.exteriorDirection hd ε (e v)))
    (hb : ∀ k w, b (pointRepresentation Z.coaction (κ k) w) = ψ k * b w) :
    letI := c
    letI := (S).coaction
    ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) V (S).V,
      ∀ y v, b ((ev) (L y v)) = areaDual δ y (e v) := by
  letI := c
  letI := (S).coaction
  have hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
    rw [hp]
    exact T.split_spans hd hδ
  obtain ⟨E,hE⟩ := ordinaryPointReciprocity N κ hκ hA hspan (compact_intersection N hd hp hk)
    χ hχ Z c
  have ht (i : Fin r) : ((C.planeTest hd i : P.k) : 𝔤) ∈
      N.parabolicData.ambientPair.inclusion.range :=
    hk _ (C.planeTest_centralizes hd i)
  obtain ⟨F,hF⟩ := C.plane_multiplicity hd N.parabolicData.compact
    (fun k ↦ (κ k).ofConv) hκ ε hs (τ := inducingRestriction N κ c)
    (σ := (pointRepresentation Z.coaction).comp κ) ψ hψ e b he hb ht hδ hA hK hfix
  refine ⟨F.trans E.symm,fun y v ↦ ?_⟩
  rw [LinearEquiv.trans_apply,← hE,E.apply_symm_apply]
  exact hF y v

end ClassicalFPP.SectionEight.DiagonalChamber
