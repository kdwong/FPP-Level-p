import ClassicalFPP.FiniteCoefficientHopf
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! The invariant algebra of a central involution on a real compact group. -/
noncomputable section
open TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ClassicalFPP.Rotation
variable {B : Type} [CommRing B] [HopfAlgebra ℝ B]
local notation "G" => WithConv (B →ₐ[ℝ] ℝ)

def shift (p : G) : B →ₐ[ℝ] B :=
  (Algebra.TensorProduct.lift ((Algebra.ofId ℝ B).comp p.ofConv)
    (AlgHom.id ℝ B) (fun _ _ ↦ Commute.all ..)).comp (Bialgebra.comulAlgHom ℝ B)

theorem shift_eval (p q : G) (b : B) :
    q.ofConv (shift p b) = (p*q).ofConv b := by
  rw [AlgHom.convMul_apply]
  unfold shift
  rw [AlgHom.comp_apply,Bialgebra.comulAlgHom_apply]
  generalize Coalgebra.comul (R := ℝ) b = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => simp [Algebra.TensorProduct.lift_tmul,Algebra.ofId_apply]

theorem shift_coefficient (p : G) (b : B) :
    shift p b = matrixCoefficient (C := B) p.ofConv.toLinearMap b := by
  rw [matrixCoefficient_def]
  change Algebra.TensorProduct.lift ((Algebra.ofId ℝ B).comp p.ofConv)
    (AlgHom.id ℝ B) (fun _ _ ↦ Commute.all ..) (Coalgebra.comul (R := ℝ) b) =
    TensorProduct.lid ℝ B (TensorProduct.map p.ofConv.toLinearMap LinearMap.id
      (Coalgebra.comul (R := ℝ) b))
  generalize Coalgebra.comul (R := ℝ) b = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => simp [Algebra.TensorProduct.lift_tmul,Algebra.smul_def]

def shiftHom (p : G) : Comodule.Hom ℝ B B B where
  toLinearMap := matrixCoefficientLinear (C := B) p.ofConv.toLinearMap
  map_coact := LinearMap.ext fun x ↦ (comul_matrixCoefficient (C := B) p.ofConv.toLinearMap x).symm

def fixed (σ : B →ₐ[ℝ] B) : Subalgebra ℝ B :=
  AlgHom.equalizer σ (AlgHom.id ℝ B)

theorem finite_fixed [Algebra.FiniteType ℝ B] (σ : B →ₐ[ℝ] B) (h : Function.Involutive σ) :
    Algebra.FiniteType ℝ (fixed σ) := by
  let A := fixed σ
  have hi (b : B) (hb : σ b = b) : IsIntegral A b :=
    isIntegral_algebraMap (x := (⟨b,hb⟩ : A))
  let : Algebra.IsIntegral A B := ⟨fun b ↦ by
    have h₁ := hi ((2 : ℝ)⁻¹ • (b + σ b)) (by rw [map_smul,map_add,h b,add_comm])
    have h₂ : IsIntegral A ((2 : ℝ)⁻¹ • (b - σ b)) := by
      apply IsIntegral.of_pow (show 0 < 2 by decide)
      apply hi
      rw [map_pow,map_smul,map_sub,h b,← neg_sub, smul_neg,neg_sq]
    have he : (2 : ℝ)⁻¹ • (b + σ b) + (2 : ℝ)⁻¹ • (b - σ b) = b := by
      rw [← smul_add,add_add_sub_cancel,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact he ▸ h₁.add h₂⟩
  let : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType ℝ A B
  let : Module.Finite A B := Algebra.IsIntegral.finite
  exact ⟨fg_of_fg_of_fg ℝ A B Algebra.FiniteType.out (by obtain ⟨hf⟩ := (inferInstance : Module.Finite A B); exact hf)
    (show Function.Injective A.val from Subtype.val_injective)⟩

/-- A finite subcomodule of fixed regular functions containing the prescribed generators. -/
theorem fixed_space (p : G) (h : Function.Involutive (shift p)) (s : Finset (fixed (shift p))) :
    ∃ V : Subcomodule ℝ B B, Module.Finite ℝ V.toSubmodule ∧
      (∀ b ∈ V, shift p b = b) ∧ ∀ x ∈ s, x.val ∈ V := by
  obtain ⟨N,hN,hn⟩ := Subcomodule.exists_finite_subcomodule_of_setFinite
    (R := ℝ) (C := B) ((Finset.finite_toSet s).image (fun x ↦ x.val))
  let : Module.Finite ℝ N := hN
  let a := ((2 : ℝ)⁻¹ • (Comodule.Hom.id ℝ B B + shiftHom p)).comp N.subtype
  have he (v : N) : a v = (2 : ℝ)⁻¹ • (v.val + shift p v.val) := by
    rw [shift_coefficient]
    rfl
  refine ⟨a.range, a.range_finite, ?_, ?_⟩
  · intro b hb
    obtain ⟨v,rfl⟩ := Comodule.Hom.mem_range.mp hb
    rw [he,map_smul,map_add,h v.val,add_comm]
  intro x hx
  let v : N := ⟨x.val,hn ⟨x,hx,rfl⟩⟩
  refine Comodule.Hom.mem_range.mpr ⟨v,?_⟩
  rw [he,show shift p v.val = v.val from x.property,← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

end ClassicalFPP.Rotation
