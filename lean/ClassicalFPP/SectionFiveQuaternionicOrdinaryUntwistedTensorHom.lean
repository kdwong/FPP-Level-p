import ClassicalFPP.SectionFiveQuaternionicOrdinaryFrobeniusProductAction
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactIrreducible
import ClassicalFPP.SectionFiveQuaternionicIndependentProductHom
import ClassicalFPP.SectionFourReductiveProductWitness
import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.SymplecticSignInnerConjugation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! The actual Frobenius quotient after the prescribed negative quarter-turn. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient

/-- Evaluation of the original product tensor is the tensor of the
two established compact symplectic representations. -/
theorem quaternionicTensor_at_symplectic_point
    (p q : ℕ) {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (a : RationalRepresentation (quaternionicCompactCoordinateAlgebra p) U)
    (b : RationalRepresentation (quaternionicCompactCoordinateAlgebra q) V)
    (g : Matrix.symplecticGroup (Fin p) ℂ) (h : Matrix.symplecticGroup (Fin q) ℂ)
    (w : U ⊗[ℂ] V) :
    atPoint (quaternionicCompactProductComplexEval p q g h) (productRationalTensor a b) w =
      TensorProduct.map (quaternionicCompactSymplecticRepresentation p a g)
        (quaternionicCompactSymplecticRepresentation q b h) w := by
  have he : atPoint (quaternionicCompactProductComplexEval p q g h) (productRationalTensor a b) =
      TensorProduct.map (quaternionicCompactSymplecticRepresentation p a g)
        (quaternionicCompactSymplecticRepresentation q b h) := by
    apply TensorProduct.ext'
    intro u v
    have ht := productRationalTensor_atPoint
      (A₁ := quaternionicCompactCoordinateAlgebra p)
      (A₂ := quaternionicCompactCoordinateAlgebra q)
      a b (quaternionicCompactProductComplexEval p q g h) u v
    have hl := congrArg (fun z ↦ atPoint z a u)
      (quaternionicCompactProductComplexEval_left p q g h)
    have hr := congrArg (fun z ↦ atPoint z b v)
      (quaternionicCompactProductComplexEval_right p q g h)
    simpa only [TensorProduct.map_tmul, quaternionicCompactSymplecticRepresentation_apply] using
      ht.trans (congrArg₂ (fun x : U ↦ fun y : V ↦ x ⊗ₜ[ℂ] y) hl hr)
  exact LinearMap.congr_fun he w

private theorem quarterTurn_intertwines (s : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (Matrix.symplecticGroup (Fin s) ℂ) V)
    (g : Matrix.symplecticGroup (Fin s) ℂ) (v : V) :
    π (symplecticSignConjugatingElement (Fin s)) (π g v) =
      π (symplecticSignConjugation (Fin s) ℂ g) (π (symplecticSignConjugatingElement (Fin s)) v) := by
  let Q := symplecticSignConjugatingElement (Fin s)
  have hss : symplecticSignConjugation (Fin s) ℂ
      (symplecticSignConjugation (Fin s) ℂ g) = g :=
    (symplecticSignConjugation (Fin s) ℂ).symm_apply_apply g
  have hQ : Q * g = symplecticSignConjugation (Fin s) ℂ g * Q := by
    simpa only [hss] using symplecticSignConjugatingElement_mul (Fin s)
      (symplecticSignConjugation (Fin s) ℂ g)
  exact (LinearMap.congr_fun (π.map_mul Q g) v).symm.trans
    ((congrArg (fun z ↦ π z v) hQ).trans (LinearMap.congr_fun (π.map_mul _ Q) v))

variable (s m : ℕ)
local notation "C₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "C₂" => quaternionicCompactCoordinateAlgebra s
local notation "C₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Coord" => ℂ ⊗[ℝ] C₀
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "IndCoord" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : CommRing IndCoord := inferInstance
private local instance : Algebra ℂ IndCoord := inferInstance
private local instance : Module ℂ IndCoord := Algebra.toModule
private local instance : HopfAlgebra ℂ IndCoord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The original Frobenius map in its prescribed tensor coordinates,
precomposed only by the fixed quarter-turn on the negative compact factor. -/
def quaternionicResidualOrdinaryUntwistedTensorMap
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V →
      ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ) →ₗ[ℂ]
        (⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ))) := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f
  letI := δ.action
  letI := productRationalTensor τ.action η.action
  let F : Hom ℂ Coord ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) (Fin δ.dim → ℂ) := hprod.choose
  let R := quaternionicCompactSymplecticRepresentation s η.action
  exact (quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam).toLinearMap.comp
    (f.toLinearMap.comp (F.toLinearMap.comp
      (TensorProduct.map LinearMap.id (R (symplecticSignConjugatingElement (Fin s))))))

variable (τ : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
  (η : CompactType (quaternionicCompactCoordinateAlgebra s))
  (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
  (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s)

/-- Every nonzero original Frobenius quotient remains surjective after
the prescribed rational product identification and fixed quarter-turn. -/
theorem quaternionicResidualOrdinaryUntwistedTensorMap_surjective :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      Function.Surjective (quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f) := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f hf
  let R := quaternionicCompactSymplecticRepresentation s η.action
  let Q := symplecticSignConjugatingElement (Fin s)
  have hQ : Function.Surjective (R Q) := by
    intro v
    refine ⟨R Q⁻¹ v, ?_⟩
    simpa only [mul_inv_cancel, map_one, Module.End.one_apply, Module.End.mul_apply] using
      (LinearMap.congr_fun (R.map_mul Q Q⁻¹) v).symm
  have hD : Function.Surjective
      (TensorProduct.map (LinearMap.id : (Fin τ.dim → ℂ) →ₗ[ℂ] _) (R Q)) :=
    TensorProduct.map_surjective Function.surjective_id hQ
  have hfSurj := quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective s m lam
    (corestrictRationalComodule (r).toCoalgHom δ.action) f hf
  exact (quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam).surjective.comp
    (hfSurj.comp (hprod.choose_spec.2.comp hD))

/-- After this fixed change of coordinates the arbitrary original
Frobenius map intertwines the untwisted independent symplectic product.
The positive residual factor retains its actual original action. -/
theorem quaternionicResidualOrdinaryUntwistedTensorMap_product :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    ∀ (f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V)
      (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
      (w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)),
      quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f
        (TensorProduct.map
          (quaternionicCompactSymplecticRepresentation (s + m) τ.action
            (quaternionicOrdinaryCompactProductHom s m ℂ g).1)
          (quaternionicCompactSymplecticRepresentation s η.action
            (symplecticLineProduct (Fin s) ℂ g.1)) w) =
        PiTensorProduct.map (fun i ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (g.1 i).val) (lam i))
          (quaternionicResidualOrdinaryUntwistedTensorMap s m τ η δ hprod lam f w) := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z lam).coaction
  intro f g w
  letI := δ.action
  letI := productRationalTensor τ.action η.action
  let F : Hom ℂ Coord ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) (Fin δ.dim → ℂ) := hprod.choose
  let C := quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam
  let R₁ := quaternionicCompactSymplecticRepresentation (s + m) τ.action
  let R₂ := quaternionicCompactSymplecticRepresentation s η.action
  let Q := symplecticSignConjugatingElement (Fin s)
  let D := TensorProduct.map (LinearMap.id : (Fin τ.dim → ℂ) →ₗ[ℂ] _) (R₂ Q)
  let F₀ := C.toLinearMap.comp (f.toLinearMap.comp F.toLinearMap)
  let L := symplecticLineProduct (Fin s) ℂ g.1
  let gp := (quaternionicOrdinaryCompactProductHom s m ℂ g).1
  let gn := (quaternionicOrdinaryCompactProductHom s m ℂ g).2
  have hF₀ (u : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) :
      F₀ (TensorProduct.map (R₁ gp) (R₂ gn) u) =
        PiTensorProduct.map (fun i ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (g.1 i).val) (lam i)) (F₀ u) := by
    let p := quaternionicCompactProductComplexEval (s + m) s gp gn
    have ht := quaternionicTensor_at_symplectic_point (s + m) s τ.action η.action gp gn u
    have hn := atPoint_natural p F.toLinearMap F.map_coact u
    have he : F (TensorProduct.map (R₁ gp) (R₂ gn) u) = atPoint p δ.action (F u) :=
      (congrArg F.toLinearMap ht.symm).trans hn.symm
    exact (congrArg (C.toLinearMap.comp f.toLinearMap) he).trans
      (quaternionicResidualOrdinaryHom_at_symplectic_product s m δ lam f g (F u))
  have hD (u : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) :
      D (TensorProduct.map (R₁ gp) (R₂ L) u) = TensorProduct.map (R₁ gp) (R₂ gn) (D u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      have h := quarterTurn_intertwines s R₂ L b
      simpa only [D, Q, gn, L, quaternionicOrdinaryCompactProductHom_right,
        TensorProduct.map_tmul, LinearMap.id_apply] using
        congrArg (fun z ↦ R₁ gp a ⊗ₜ[ℂ] z) h
  change F₀ (D (TensorProduct.map (R₁ gp) (R₂ L) w)) = _
  exact (congrArg F₀ (hD w)).trans (hF₀ (D w))

end ClassicalFPP.SectionFive
