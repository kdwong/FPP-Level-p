import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagColumnImage
import ClassicalFPP.SectionSixRankOne

/-! Elimination of transverse coefficients by rotations fixing the end point. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}

namespace EndRestriction
variable {G : Type} [Group G]

structure Coordinates (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) (r : G →* K) (q : G → Option (Fin R.d) → ℂ) where
  axis : Option (Fin R.d) → R.LargeSpace
  small : ∀ k, ρ (r k) = 1
  orbit : ∀ k, α (r k) (axis none) = ∑ i, q k i • axis i
  total : ∀ x, x ∈ Submodule.span ℂ
    ({v | ∀ k, α (r k) v = v} ∪ Set.range fun l ↦ α (r l) (axis none))

variable {r : G →* K} {q : G → Option (Fin R.d) → ℂ}
variable (B : Coordinates (R := R) α ρ r q)
    {n : ℕ}

include B in
theorem fixed (k : G) (x : R.ColumnSpace n) :
    R.columnRepresentation ρ n (r k) x = x := by
  have h (a) : ρ (r k) (Pi.basisFun ℂ R.Axis a) =
      (1 : ℂ) • Pi.basisFun ℂ _ a := by rw [B.small,one_smul]; rfl
  have he : R.columnRepresentation ρ n (r k) = LinearMap.id := by
    apply (R.columnBasis n).ext
    intro i
    rw [columnBasis, diagonal_columns ρ _ _ (fun _ ↦ 1) h]
    simp
  rw [he]
  rfl

variable (φ : Dual ℂ U)

/-- A coordinate is either a translate of the distinguished one, or odd
under a diagonal rotation fixing the evaluation. -/
def Symmetries (τ : Representation ℂ K U) : Prop :=
  ∀ i, (∃ l : G, ∀ k, q k i = q (k*l) none) ∨
    ∃ s : G, (∀ v, φ (τ (r s) v) = φ v) ∧ α (r s) (B.axis i) = -B.axis i ∧
      ∀ j, ∃ a : ℂ, α (r s) (B.axis j) = a • B.axis j

local notation "V" => R.LargeSpace ⊗[ℂ] R.ColumnSpace n
local notation "π" => α.tprod (R.columnRepresentation ρ n)
variable (j : τ.IntertwiningMap (α.tprod (R.columnRepresentation ρ n))) (hj : Function.Injective j)

include hj in
theorem extend (hs : Symmetries B φ τ) (S : Finset (Option (Fin R.d))) :
    ∃ f : Dual ℂ (V), (∀ x, f (j x) = φ x) ∧
      ∀ i ∈ S, (∃ l : G, ∀ k, q k i = q (k*l) none) ∨ ∀ y, f (B.axis i ⊗ₜ[ℂ] y) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective j.toLinearMap
      (LinearMap.ker_eq_bot.mpr hj)
    refine ⟨φ.comp g,fun x ↦ congrArg φ (LinearMap.congr_fun hg x),by simp⟩
  | @insert i S hi ih =>
    obtain ⟨f,hf,ht⟩ := ih
    rcases hs i with h|⟨s,he,ha,hd⟩
    · exact ⟨f,hf,by simpa only [Finset.forall_mem_insert] using And.intro (Or.inl h) ht⟩
    let g := (2 : ℂ)⁻¹ • (f + f.comp ((π) (r s)))
    have hg (x : R.LargeSpace) (y : R.ColumnSpace n) :
        g (x ⊗ₜ[ℂ] y) = (2 : ℂ)⁻¹ * (f (x ⊗ₜ[ℂ] y) + f ((α (r s) x) ⊗ₜ[ℂ] y)) := by
      simp only [g,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
        smul_eq_mul,Representation.tprod_apply,TensorProduct.map_tmul,fixed B]
    refine ⟨g,?_,?_⟩
    · intro x
      simp only [g,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,smul_eq_mul,
        ← j.isIntertwining,hf,he]
      ring
    rw [Finset.forall_mem_insert]
    refine ⟨.inr (fun y ↦ ?_),?_⟩
    · rw [hg,ha,TensorProduct.neg_tmul,map_neg,add_neg_cancel,mul_zero]
    intro k hk
    rcases ht k hk with h|h
    · exact .inl h
    right
    intro y
    obtain ⟨a,ha⟩ := hd k
    rw [hg,ha,← TensorProduct.smul_tmul',map_smul,h,smul_zero,add_zero,mul_zero]

#print axioms extend
end EndRestriction
end ClassicalFPP.SectionSix.IntegralDatum
