import ClassicalFPP.SectionFiveQuaternionicIndependentRationalHom
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! A single nonzero map intertwines every complex point of the prescribed independent product. -/

noncomputable section
open Matrix WithConv ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- The original rational compact representation regarded as a
representation of its prescribed complex symplectic matrices. -/
def quaternionicCompactSymplecticRepresentation (r : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) V) :
    Representation ℂ (Matrix.symplecticGroup (Fin r) ℂ) V :=
  (pointRepresentation c).comp (quaternionicCompactSymplecticPointEquiv r).symm.toMonoidHom

theorem quaternionicCompactSymplecticRepresentation_apply (r : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) V)
    (g : Matrix.symplecticGroup (Fin r) ℂ) (v : V) :
    quaternionicCompactSymplecticRepresentation r c g v =
      atPoint (quaternionicCompactComplexEval r g) c v := by
  change atPoint ((quaternionicCompactSymplecticPointEquiv r).symm g).ofConv c v = _
  rw [quaternionicCompactSymplecticPointEquiv_symm]

/-- The original highest-weight hypothesis gives a nonzero map
intertwining all complex points of the full independent symplectic product. -/
theorem originalCompactType_independentProduct_hom
    (n : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (lam : Fin (n + 1) → ℕ)
    (hη : OriginalCompactTypeHighest n η (minusculeRowWeight (fun i ↦ (lam i : ℂ)))) :
    let W := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)
    letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
    ∃ f : (Fin η.dim → ℂ) →ₗ[ℂ] W, f ≠ 0 ∧
      ∀ (g : Fin (n + 1) → Matrix.symplecticGroup (Fin 1) ℂ) (v : Fin η.dim → ℂ),
        f (quaternionicCompactSymplecticRepresentation (n + 1) η.action
          (symplecticLineProduct (Fin (n + 1)) ℂ g) v) =
            PiTensorProduct.map
              (fun i ↦ symmetricPowerLinearMap (symplecticLinePairAction (g i).val) (lam i)) (f v) := by
  let W := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let δ := fun i : Fin (n + 1) ↦
    quaternionicCompactSymplecticRepresentation 1 (quaternionicCompactLineSymmetric (lam i))
  let ρ := (quaternionicCompactSymplecticRepresentation (n + 1) η.action).comp
    (symplecticLineProduct (Fin (n + 1)) ℂ)
  let σ := externalPiTensorProduct δ
  obtain ⟨u, f, hu, hf, hfu, hline⟩ := originalCompactType_independentLines_rational_hom n η lam hη
  refine ⟨f, hf, ?_⟩
  have haxis (i : Fin (n + 1)) (g : Matrix.symplecticGroup (Fin 1) ℂ) (w : W) :
      atPoint (quaternionicCompactComplexEval 1 g)
        (quaternionicSymmetricTensorFactorComodule lam i) w = σ (Pi.mulSingle i g) w := by
    have hpure (v : ∀ j : Fin (n + 1), Sym[ℂ]^(lam j) (ℂ × ℂ)) :
        atPoint (quaternionicCompactComplexEval 1 g)
          (quaternionicSymmetricTensorFactorComodule lam i) (PiTensorProduct.tprod ℂ v) =
            σ (Pi.mulSingle i g) (PiTensorProduct.tprod ℂ v) := by
      have hp := piTensorFactorComodule_atPoint_tprod
        (V := fun j : Fin (n + 1) ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)) i
        (quaternionicCompactLineSymmetric (lam i)) (quaternionicCompactComplexEval 1 g) v
      have hx : PiTensorProduct.tprod ℂ
          (Function.update v i (atPoint (quaternionicCompactComplexEval 1 g)
            (quaternionicCompactLineSymmetric (lam i)) (v i))) =
              σ (Pi.mulSingle i g) (PiTensorProduct.tprod ℂ v) := by
        have hσ (g₀ : Fin (n + 1) → Matrix.symplecticGroup (Fin 1) ℂ) (v₀ : W) :
            σ g₀ v₀ = PiTensorProduct.map (fun j ↦ δ j (g₀ j)) v₀ := rfl
        rw [hσ, PiTensorProduct.map_tprod]
        congr 1
        funext j
        by_cases hji : j = i
        · subst j
          simp only [Function.update_self, Pi.mulSingle_eq_same]
          exact (quaternionicCompactSymplecticRepresentation_apply 1
            (quaternionicCompactLineSymmetric (lam i)) g (v i)).symm
        · simp only [Function.update_of_ne hji, Pi.mulSingle_eq_of_ne hji,
            map_one, Module.End.one_apply]
      exact hp.trans hx
    have hw : w ∈ Submodule.span ℂ (Set.range (PiTensorProduct.tprod ℂ
        (s := fun j : Fin (n + 1) ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))) := by
      rw [PiTensorProduct.span_tprod_eq_top]
      trivial
    induction hw using Submodule.span_induction with
    | mem v hv => obtain ⟨z, rfl⟩ := hv; exact hpure z
    | zero => simp only [map_zero]
    | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
    | smul c x hx ih => simp only [map_smul, ih]
  have hsingle (i : Fin (n + 1)) (g : Matrix.symplecticGroup (Fin 1) ℂ) (v : Fin η.dim → ℂ) :
      f (ρ (Pi.mulSingle i g) v) = σ (Pi.mulSingle i g) (f v) := by
    let p := quaternionicCompactComplexEval 1 g
    have h := (atPoint_natural p f (hline i) v).symm
    rw [SectionFour.pairCoordinate_corestrict_atPoint,
      quaternionicCompactLineRestriction_toAlgHom, quaternionicCompactLineCoordinate_point,
      quaternionicCompactSymplecticPointHom_eval] at h
    change f (quaternionicCompactSymplecticRepresentation (n + 1) η.action
      (symplecticLineInclusion (Fin (n + 1)) ℂ i g) v) = _
    rw [quaternionicCompactSymplecticRepresentation_apply]
    exact h.trans (haxis i g (f v))
  have hfull (g : Fin (n + 1) → Matrix.symplecticGroup (Fin 1) ℂ) :
      ∀ v, f (ρ g v) = σ g (f v) := by
    rw [← Finset.noncommProd_mulSingle g]
    apply Finset.noncommProd_induction _ _ _
      (fun q : Fin (n + 1) → Matrix.symplecticGroup (Fin 1) ℂ ↦
        ∀ v, f (ρ q v) = σ q (f v))
    · intro x y hx hy v
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]
    · intro v
      rw [map_one, map_one]
      rfl
    · intro i _
      exact hsingle i (g i)
  intro g v
  have hδ : (fun j ↦ δ j (g j)) =
      (fun j ↦ symmetricPowerLinearMap (symplecticLinePairAction (g j).val) (lam j)) := by
    funext j
    apply LinearMap.ext
    intro w
    rw [quaternionicCompactSymplecticRepresentation_apply]
    exact LinearMap.congr_fun (quaternionicCompactLineSymmetric_atPoint (lam j) (g j)) w
  have h := hfull g v
  change f (quaternionicCompactSymplecticRepresentation (n + 1) η.action
    (symplecticLineProduct (Fin (n + 1)) ℂ g) v) = PiTensorProduct.map (fun j ↦ δ j (g j)) (f v) at h
  rwa [hδ] at h

end ClassicalFPP.SectionFive
