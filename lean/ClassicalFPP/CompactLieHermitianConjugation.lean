import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.PairHermitianDualExact

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.PairConjugation

variable {B g k : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing k] [LieAlgebra ℂ k] {P : PairCoordinates B g} {K : PairCoordinates B k}

/-- Conjugation restricts along a compatible Lie inclusion with unchanged compact group. -/
def restrictLie (γ : PairConjugation P) (i : k →ₗ⁅ℂ⁆ g) (hi : Function.Injective i)
    (ht : i.comp K.inclusion = P.inclusion)
    (ha : (i.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)
    (c : k ≃ₛₗ[starRingEnd ℂ] k) (hc : ∀ x, i (c x) = γ.lie (i x)) : PairConjugation K where
  coordinate := γ.coordinate
  lie := c
  involutive x := hi ((hc (c x)).trans ((congrArg γ.lie (hc x)).trans (γ.involutive (i x))))
  bracket x y := hi (by rw [hc, LieHom.map_lie, γ.bracket, LieHom.map_lie, hc, hc])
  adjoint p x := hi <| calc
    i (c (atPoint p.ofConv K.adjoint x)) = γ.lie (i (atPoint p.ofConv K.adjoint x)) := hc _
    _ = γ.lie (atPoint p.ofConv P.adjoint (i x)) :=
      congrArg γ.lie (atPoint_natural p.ofConv i.toLinearMap ha x).symm
    _ = atPoint (γ.coordinate.point p).ofConv P.adjoint (γ.lie (i x)) := γ.adjoint p (i x)
    _ = i (atPoint (γ.coordinate.point p).ofConv K.adjoint (c x)) :=
      (congrArg (atPoint (γ.coordinate.point p).ofConv P.adjoint) (hc x).symm).trans
        (atPoint_natural (γ.coordinate.point p).ofConv i.toLinearMap ha (c x))
  inclusion t := hi <| calc
    i (c (K.inclusion t)) = γ.lie (i (K.inclusion t)) := hc _
    _ = γ.lie (P.inclusion t) := congrArg γ.lie (DFunLike.congr_fun ht t)
    _ = P.inclusion (γ.coordinate.tangent t) := γ.inclusion t
    _ = i (K.inclusion (γ.coordinate.tangent t)) := (DFunLike.congr_fun ht _).symm

end ClassicalFPP.PairConjugation

namespace ClassicalFPP.GKModule

universe u
variable {B g k : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing k] [LieAlgebra ℂ k] {P : PairCoordinates B g} {K : PairCoordinates B k}
  (γ : PairConjugation P) (i : k →ₗ⁅ℂ⁆ g) (hi : Function.Injective i)
  (ht : i.comp K.inclusion = P.inclusion)
  (ha : (i.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)
  (c : k ≃ₛₗ[starRingEnd ℂ] k) (hc : ∀ x, i (c x) = γ.lie (i x))
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hK : EnvelopingCoaction.PreservesBracket K.adjoint)

local notation "Res" => restrictLieFunctor i ht ha
local notation "γK" => PairConjugation.restrictLie γ i hi ht ha c hc
local notation "HP" => restrictedHermitianDualFunctor γ hB hP
local notation "HK" => restrictedHermitianDualFunctor (γK) hB hK

set_option maxHeartbeats 1150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the Lie algebra commutes with rational Hermitian duality
while retaining the compact group. The comparison preserves evaluation. -/
def restrictedHermitianDual_restrictLieNatIso :
    HP ⋙ Res ≅ (Res).op ⋙ HK := by
  let component (X : GKModule.{u} P) :
      (Res).obj ((HP).obj (Opposite.op X)) ≅ (HK).obj (Opposite.op ((Res).obj X)) := by
    let Y := (Res).obj X
    let A := (Res).obj ((HP).obj (Opposite.op X))
    let T := (HK).obj (Opposite.op Y)
    have hinter : A.Intertwines T (LinearMap.id : A.V →ₗ[ℂ] T.V) := by
      refine ⟨?_, ?_⟩
      swap
      · change T.coact ∘ₗ LinearMap.id = TensorProduct.map LinearMap.id LinearMap.id ∘ₗ A.coact
        simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
      intro x f
      apply restrictedHermitianEvaluation_injective Y (γK) hB hK
      apply LinearMap.ext
      intro v
      change restrictedHermitianEvaluation X γ hB hP
          ((restrictedHermitianDual X γ hB hP).action (i x) f) v =
        restrictedHermitianEvaluation Y (γK) hB hK
          ((restrictedHermitianDual Y (γK) hB hK).action x f) v
      rw [restrictedHermitianDual_action_apply, restrictedHermitianDual_action_apply]
      change -restrictedHermitianEvaluation X γ hB hP f (X.action (γ.lie (i x)) v) =
        -restrictedHermitianEvaluation X γ hB hP f (X.action (i (c x)) v)
      rw [hc]
    exact isoOfBijective (ofMap LinearMap.id hinter) Function.bijective_id
  refine NatIso.ofComponents (fun X ↦ component X.unop) ?_
  intro X Y f
  apply hom_ext
  apply LinearMap.ext
  intro φ
  apply restrictedHermitianEvaluation_injective ((Res).obj Y.unop) (γK) hB hK
  apply LinearMap.ext
  intro v
  change restrictedHermitianEvaluation Y.unop γ hB hP (linearMap ((HP).map f) φ) v =
    restrictedHermitianEvaluation ((Res).obj Y.unop) (γK) hB hK
      (linearMap ((HK).map ((Res).map f.unop).op) φ) v
  exact (restrictedHermitianDualFunctor_evaluation γ hB hP f.unop φ v).trans
    (restrictedHermitianDualFunctor_evaluation (γK) hB hK ((Res).map f.unop) φ v).symm

theorem restrictedHermitianDual_restrictLieNatIso_evaluation
    (X : GKModule.{u} P) (f : ((HP).obj (Opposite.op X)).V) (v : X.V) :
    restrictedHermitianEvaluation ((Res).obj X) (γK) hB hK
      (linearMap ((restrictedHermitianDual_restrictLieNatIso γ i hi ht ha c hc hB hP hK).hom.app
        (Opposite.op X)) f) v =
    restrictedHermitianEvaluation X γ hB hP f v := rfl

end ClassicalFPP.GKModule

namespace ClassicalFPP.CartanPair

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)

private theorem realConjugation_mem_k {x : ℂ ⊗[ℝ] g₀} (hx : x ∈ P.k) :
    complexificationConjugation g₀ x ∈ P.k := by
  obtain ⟨v, rfl⟩ := hx
  let j := complexificationLieHom P.kReal.incl
  change complexificationConjugation g₀ (j v) ∈ P.k
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    refine ⟨conj c ⊗ₜ[ℝ] y, ?_⟩
    exact (complexificationConjugation_tmul g₀ c (y : g₀)).symm
  | add x y h₁ h₂ => rw [map_add, map_add]; exact P.k.add_mem h₁ h₂

/-- Real conjugation on the complexified compact Lie algebra. -/
def compactLieConjugation : P.k ≃ₛₗ[starRingEnd ℂ] P.k where
  toFun x := ⟨complexificationConjugation g₀ (x : ℂ ⊗[ℝ] g₀), P.realConjugation_mem_k x.property⟩
  invFun x := ⟨complexificationConjugation g₀ (x : ℂ ⊗[ℝ] g₀), P.realConjugation_mem_k x.property⟩
  left_inv x := Subtype.ext (complexificationConjugation_involutive g₀ x)
  right_inv x := Subtype.ext (complexificationConjugation_involutive g₀ x)
  map_add' x y := Subtype.ext (map_add (complexificationConjugation g₀) (x : ℂ ⊗[ℝ] g₀) y)
  map_smul' c x := Subtype.ext (complexificationConjugation_smul g₀ c x)

end ClassicalFPP.CartanPair

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀)

/-- The real structure on the algebraic compact Lie pair. -/
def compactLiePairConjugation (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hP : P.AdjointDefinedOverReal) : PairConjugation (P.compactLiePair hC) :=
  (P.pairCoordinatesConjugation hP).restrictLie P.k.incl Subtype.val_injective
    (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC) P.compactLieConjugation (fun _ ↦ rfl)

end ClassicalFPP.CartanPair

namespace ClassicalFPP.ProperThetaStableParabolic

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- The same compact Lie conjugation with the compact Levi group. -/
def compactLieAtLeviGroupConjugation (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hP : P.AdjointDefinedOverReal) : PairConjugation (Q.compactLieAtLeviGroup hC) :=
  (Q.ambientPairConjugation hP).restrictLie P.k.incl Subtype.val_injective
    (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
    P.compactLieConjugation (fun _ ↦ rfl)

end ClassicalFPP.ProperThetaStableParabolic
