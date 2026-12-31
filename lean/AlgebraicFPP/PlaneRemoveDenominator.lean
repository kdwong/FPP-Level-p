import SharedGK.Modules.Basic
import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.RegularHomTranslation
import ClassicalFPP.RationalTangent

/-! A common denominator on a finite translation module can be removed
by evaluation at the inverse. -/
noncomputable section
open CategoryTheory TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 470000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
variable {A C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing C] [HopfAlgebra ℂ C]
  (w : C →ₐc[ℂ] A)

abbrev shift (p : A →ₐ[ℂ] ℂ) : Module.End ℂ A := atPoint p inferInstance

theorem shift_mul (hs : AlgebraicPointsSeparate A) (p : WithConv (A →ₐ[ℂ] ℂ)) (a b : A) :
    shift p.ofConv (a*b) = shift p.ofConv a * shift p.ofConv b := by
  apply hs
  intro q
  change (toConv q).ofConv _ = (toConv q).ofConv _
  unfold shift
  rw [regular_atPoint_eval p (toConv q),map_mul,map_mul,
    regular_atPoint_eval p (toConv q),regular_atPoint_eval p (toConv q)]

local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
local notation "T" => WithConv (C →ₐ[ℂ] ℂ)

def restrictPoint : G →* T where
  toFun p := toConv (p.ofConv.comp w.toAlgHom)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    exact CoalgHomClass.counit_comp_apply w x
  map_mul' p q := congrArg WithConv.toConv (AlgHom.convMul_comp_bialgHom_distrib p q w)

theorem translate_pull (hs : AlgebraicPointsSeparate A) (p : G) (c : C) :
    shift p.ofConv (w c) = w (shift (restrictPoint w p).ofConv c) := by
  apply hs
  intro b
  change (toConv b).ofConv _ = (restrictPoint w (toConv b)).ofConv _
  unfold shift
  rw [regular_atPoint_eval p (toConv b),regular_atPoint_eval,←map_mul]
  rfl

private theorem dual_section (f : C →ₗ[ℂ] A) :
    ∃ s : A →ₗ[ℂ] C, ∀ x, f (s (f x)) = f x := by
  obtain ⟨t, ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨r, hr⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨t.comp r, fun x ↦ ?_⟩
  have he : r (f x) = f.rangeRestrict x := LinearMap.congr_fun hr (f.rangeRestrict x)
  rw [LinearMap.comp_apply,he]
  exact congrArg Subtype.val (LinearMap.congr_fun ht (f.rangeRestrict x))

def diagonalEvaluation (f : C →ₗ[ℂ] C) (c : C) : C :=
  LinearMap.mul' ℂ C (TensorProduct.map f (HopfAlgebra.antipode ℂ) (Coalgebra.comul c))

theorem diagonal_eval (f : C →ₗ[ℂ] C) (c : C) (p : T) :
    p.ofConv (diagonalEvaluation f c) = p.ofConv (f (shift (p⁻¹).ofConv c)) := by
  rw [diagonalEvaluation]
  change _ = p.ofConv (f (LinearMap.tensorComponent (p⁻¹).ofConv.toLinearMap
    (Coalgebra.comul (R := ℂ) c)))
  generalize Coalgebra.comul (R := ℂ) c = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul,LinearMap.mul'_apply,map_mul,LinearMap.tensorComponent_tmul,
      map_smul,map_smul,smul_eq_mul,mul_comm]
    rfl

theorem remove_denominator (hs : AlgebraicPointsSeparate A) (x : A) (c : C)
    (he : Coalgebra.counit (R := ℂ) c = 1)
    (hx : ∀ p : G, x * shift p.ofConv (w c) ∈ Set.range w) : x ∈ Set.range w := by
  obtain ⟨s,hs'⟩ := dual_section w.toAlgHom.toLinearMap
  let f : C →ₗ[ℂ] C := s.comp ((LinearMap.mul ℂ A x).comp w.toAlgHom.toLinearMap)
  refine ⟨diagonalEvaluation f c,?_⟩
  apply hs
  intro b
  let p := toConv b
  change (restrictPoint w p).ofConv (diagonalEvaluation f c) = p.ofConv x
  rw [diagonal_eval,←map_inv]
  change p.ofConv (w (s (x * w (shift (restrictPoint w p⁻¹).ofConv c)))) = _
  rw [←translate_pull w hs]
  obtain ⟨y,hy⟩ := hx p⁻¹
  have H : w (s (w y)) = w y := hs' y
  rw [←hy,H,hy,map_mul,shift,regular_atPoint_eval,mul_inv_cancel]
  change p.ofConv x * Coalgebra.counit (R := ℂ) (w c) = _
  rw [CoalgHomClass.counit_comp_apply,he,mul_one]

#print axioms remove_denominator
end ClassicalFPP.ABPTV.InvariantDifferentials
