import AlgebraicFPP.RealCompactRoots
import AlgebraicFPP.TypeACartan
import AlgebraicFPP.ImaginaryCompact
import AlgebraicFPP.CompactChamber

/-! The compact diagonal of the special linear group over the reals.
For a group of type D the last coordinate may vanish on the original
chamber element. We determine the imaginary subspace before choosing
a regular diagonal for the full Cartan. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

theorem double_axis (hn : 2 ≤ n ∨ odd = true) (i : Fin n) :
    ∃ α β : D.h.root, α.val.toLinear + β.val.toLinear =
      weight C.q (axis i + axis i) := by
  rcases hn with hn|ho
  · haveI : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hn)
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨α,ha⟩ := C.difference_root hj.symm
    obtain ⟨β,hb⟩ := C.sum_root hj.symm
    refine ⟨α,β,?_⟩
    rw [ha,hb,← map_add]
    congr 1
    abel
  · obtain ⟨α,ha⟩ := C.short_root ho i
    exact ⟨α,α,by rw [ha,map_add]⟩

theorem imaginary_diagonal (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (r : Fin n → ℝ) :
    ∃ T : P.kReal, ((TypeC.diag C.q r : D.h) : P.k).val =
      Complex.I ⊗ₜ[ℝ] (T : g₀) := by
  let S := TypeC.diag C.q (fun i ↦ r i / 2)
  obtain ⟨Y,hY,hy⟩ := D.imaginary_projection hD S
  have he : Y = TypeC.diag C.q r := by
    apply C.q.injective
    funext i
    obtain ⟨α,β,he⟩ := C.double_axis hn i
    have h (a : D.h.root) :
        (a.val.toLinear : Module.Dual ℂ D.h) Y =
          (2 : ℂ) * (((a.val S).re : ℂ)) := by
      apply Complex.ext
      · simpa [Complex.mul_re] using hy a
      · simpa [Complex.mul_im] using Complex.conj_eq_iff_im.mp (D.imaginary_root_real a hY)
    have hr := congrArg (fun f : Module.Dual ℂ D.h ↦ f Y) he
    change (α.val.toLinear + β.val.toLinear : Module.Dual ℂ D.h) Y =
      weight C.q (axis i + axis i) Y at hr
    have hs := congrArg (fun f : Module.Dual ℂ D.h ↦ (f S).re) he
    change ((α.val.toLinear + β.val.toLinear : Module.Dual ℂ D.h) S).re =
      (weight C.q (axis i + axis i) S).re at hs
    rw [LinearMap.add_apply, h α, h β, map_add, LinearMap.add_apply, C.axis_eval] at hr
    rw [LinearMap.add_apply, Complex.add_re, map_add, LinearMap.add_apply, C.axis_eval,
      Complex.add_re] at hs
    simp only [S,TypeC.diag,LinearEquiv.apply_symm_apply,Complex.ofReal_re] at hs ⊢
    change (α.val S).re + (β.val S).re = r i / 2 + r i / 2 at hs
    have hs' : (α.val S).re + (β.val S).re = r i := hs.trans (add_halves _)
    rw [← mul_add,← Complex.ofReal_add,hs'] at hr
    linear_combination -hr / 2
  rw [← he]
  exact imaginary_compact_of_involutions _ _
    ((cartan_compact_iff_complexTheta_fixed P _).mp Y.val.property) hY

def matrixRealization : MatrixRealization 𝔤 (J) :=
  ⟨C.phi,C.injective,C.units⟩

def embed (H : D.h) : C.matrixRealization.h :=
  ⟨H.val.val,C.matrixRealization.contains (C.diagonal H)⟩

theorem entry_embed (T : C.matrixRealization.h) (i : J) (H : D.h) :
    (C.matrixRealization.coordinates T).e i (C.embed H) = entries (C.q H) i := by
  change C.phi H.val.val i i = _
  rw [C.diagonal,Matrix.diagonal_apply_eq]

theorem compact_diagonal (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (T : C.matrixRealization.h) (z : (J) → ℝ)
    (hz : ∀ i, z (.inr (.inr i)) = -z (.inr (.inl i))) (h0 : ∀ i, z (.inl i) = 0) :
    ∃ (H : (C.matrixRealization.positive T).h) (X : P.kReal),
      H.val = Complex.I ⊗ₜ[ℝ] (X : g₀) ∧
      ∀ j, (C.matrixRealization.coordinates T).e j H = (z j : ℂ) := by
  let r := fun i ↦ z (.inr (.inl i))
  obtain ⟨X,hX⟩ := C.imaginary_diagonal hD hn r
  refine ⟨C.embed (TypeC.diag C.q r),X,hX,?_⟩
  rintro (i|i|i) <;> rw [C.entry_embed] <;> simp [entries,TypeC.diag,r,hz,h0]


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
