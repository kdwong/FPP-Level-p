import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleLie

/-! Matrix coefficients on an extension by the scalar circle. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle

variable {K J V : Type} [Group K] [Group J] [AddCommGroup V] [Module ℂ V]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  (q : K × ℂˣ →* J) (p : l →ₗ⁅ℂ⁆ g) (d : l →ₗ⁅ℂ⁆ ℂ)

open Representation

/-- The regular functions of the quotient pull back to regular functions
on the subgroup. Conversely, a function descending from a regular function
of fixed scalar degree is regular on the quotient. -/
structure Quotient (G : ComplexAffineGroup K) (F : ComplexAffineGroup J)
    (q : K × ℂˣ →* J) : Prop where
  onto : Function.Surjective q
  restricts : ∀ b : F.Coord, ∃ c, ∀ k, G.point k c = F.point (q (k,1)) b
  regular : ∀ (a : ℕ) (c : G.Coord) (f : J → ℂ),
    (∀ k t, f (q (k,t)) = (t : ℂ) ^ a * G.point k c) → F.Regular f

/-- The two components of a tangent vector on the quotient. The formula
on regular functions is the differential of multiplication, with the
last coordinate measured by the logarithmic differential on the circle. -/
def Tangents (H : HarishChandraPair K g) (Q : HarishChandraPair J l)
    (q : K × ℂˣ →* J) (p : l →ₗ⁅ℂ⁆ g) (d : l →ₗ⁅ℂ⁆ ℂ) : Prop :=
  ∀ Y : Q.group.Lie, ∃ X : H.group.Lie, p (Q.embedding Y) = H.embedding X ∧
    ∀ (a : ℕ) (c : H.group.Coord) (b : Q.group.Coord),
      (∀ k t, Q.group.point (q (k,t)) b = (t : ℂ) ^ a * H.group.point k c) →
      Q.group.tangent Y b =
        H.group.tangent X c + (a : ℂ) * d (Q.embedding Y) * H.group.point 1 c

variable (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (τ : Representation ℂ J V) (a : ℕ)
  (he : ∀ k t, τ (q (k,t)) = ((t : ℂ) ^ a) • ρ k)

include he in
theorem rational {G : ComplexAffineGroup K} {F : ComplexAffineGroup J}
    (hq : Quotient G F q) (hr : G.IsRational ρ) : F.IsRational τ := by
  constructor
  · intro v
    obtain ⟨S,hv,hf⟩ := hr.1 v
    let T : Subrepresentation τ := ⟨S.toSubmodule,by
      intro j w hw
      obtain ⟨⟨k,t⟩,rfl⟩ := hq.onto j
      rw [he,LinearMap.smul_apply]
      exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule k hw)⟩
    exact ⟨T,hv,hf⟩
  · intro v f
    obtain ⟨c,hc⟩ := hr.2 v f
    apply hq.regular a c
    intro k t
    rw [he,LinearMap.smul_apply,map_smul,smul_eq_mul,hc]

include he in
theorem hasDifferential (h : Tangents H Q q p d)
    (hρ : IsGKModule H ρ σ) (hτ : Q.group.IsRational τ) (Y : Q.group.Lie) :
    Q.group.HasDifferential τ Y (differential p d σ a (Q.embedding Y)) := by
  intro v f
  obtain ⟨X,hX,hd⟩ := h Y
  obtain ⟨c,hc,hc'⟩ := hρ.2.2 X v f
  obtain ⟨b,hb⟩ := hτ.2 v f
  refine ⟨b,hb,?_⟩
  have hb' (k : K) (t : ℂˣ) :
      Q.group.point (q (k,t)) b = (t : ℂ) ^ a * H.group.point k c := by
    simp only [hb,he,LinearMap.smul_apply,map_smul,smul_eq_mul,hc]
  rw [hd a c b hb',hc',hc,map_one,Module.End.one_apply,differential_apply,hX,
    map_add,map_smul,smul_eq_mul]

include he in
theorem compatible
    (hq : Quotient H.group Q.group q) (ht : Tangents H Q q p d)
    (hp : ∀ k t x, p (Q.adjoint (q (k,t)) x) = H.adjoint k (p x))
    (hd : ∀ j x, d (Q.adjoint j x) = d x) (hs : IsGKModule H ρ σ) :
    IsGKModule Q τ (differential p d σ a) := by
  have hr := rational q ρ τ a he hq hs.1
  exact ⟨hr,covariance q p d ρ σ τ a he hq.onto hp hd hs,
    hasDifferential q p d ρ σ τ a he ht hs hr⟩

end ABPTV.ScalarCircle
end ClassicalFPP
