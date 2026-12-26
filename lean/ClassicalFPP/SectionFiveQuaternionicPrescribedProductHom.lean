import ClassicalFPP.SectionFiveQuaternionicIndependentProductHom
import ClassicalFPP.SymplecticSignInnerConjugation

/-! A nonzero intertwiner for the exact sign-conjugate negative factor of ordinary induction. -/

noncomputable section
open Matrix ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- The original compact highest-weight hypothesis gives a nonzero
intertwiner for the exact prescribed sign-conjugate product embedding in
the negative factor of ordinary quaternionic induction. -/
theorem originalCompactType_prescribedProduct_hom
    (n : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (lam : Fin (n + 1) → ℕ)
    (hη : OriginalCompactTypeHighest n η (minusculeRowWeight (fun i ↦ (lam i : ℂ)))) :
    let W := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)
    letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
    ∃ f : (Fin η.dim → ℂ) →ₗ[ℂ] W, f ≠ 0 ∧
      ∀ (g : Fin (n + 1) → Matrix.symplecticGroup (Fin 1) ℂ) (v : Fin η.dim → ℂ),
        f (quaternionicCompactSymplecticRepresentation (n + 1) η.action
          (symplecticSignConjugation (Fin (n + 1)) ℂ
            (symplecticLineProduct (Fin (n + 1)) ℂ g)) v) =
              PiTensorProduct.map
                (fun i ↦ symmetricPowerLinearMap (symplecticLinePairAction (g i).val) (lam i)) (f v) := by
  let W := ⨂[ℂ] i : Fin (n + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let τ := quaternionicCompactSymplecticRepresentation (n + 1) η.action
  let Q := symplecticSignConjugatingElement (Fin (n + 1))
  obtain ⟨f, hf, hfg⟩ := originalCompactType_independentProduct_hom n η lam hη
  let F := f.comp (τ Q)
  have hsurj : Function.Surjective (τ Q) := by
    intro v
    refine ⟨τ Q⁻¹ v, ?_⟩
    have h := LinearMap.congr_fun (τ.map_mul Q Q⁻¹) v
    simpa only [mul_inv_cancel, map_one, Module.End.one_apply, Module.End.mul_apply] using h.symm
  refine ⟨F, ?_, fun g v ↦ ?_⟩
  · intro hz
    apply hf
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := hsurj v
    exact LinearMap.congr_fun hz w
  · have hc : τ Q
        (τ (symplecticSignConjugation (Fin (n + 1)) ℂ
          (symplecticLineProduct (Fin (n + 1)) ℂ g)) v) =
          τ (symplecticLineProduct (Fin (n + 1)) ℂ g) (τ Q v) := by
      calc
        _ = τ (Q * symplecticSignConjugation (Fin (n + 1)) ℂ
            (symplecticLineProduct (Fin (n + 1)) ℂ g)) v :=
          (LinearMap.congr_fun (τ.map_mul Q _) v).symm
        _ = τ (symplecticLineProduct (Fin (n + 1)) ℂ g * Q) v :=
          congrArg (fun z ↦ τ z v)
            (symplecticSignConjugatingElement_mul (Fin (n + 1)) _)
        _ = _ := LinearMap.congr_fun (τ.map_mul _ Q) v
    change f (τ Q (τ (symplecticSignConjugation (Fin (n + 1)) ℂ
      (symplecticLineProduct (Fin (n + 1)) ℂ g)) v)) = _
    rw [hc]
    exact hfg g (τ Q v)

end ClassicalFPP.SectionFive
