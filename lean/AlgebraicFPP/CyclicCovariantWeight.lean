import ClassicalFPP.SectionFiveTensorHighest

/-! Cyclic weight vectors and the action of commuting operators. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFive
variable {g M E : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup M] [Module ℂ M] [LieRingModule g M] [LieModule ℂ g M]
  [AddCommGroup E] [Module ℂ E] [LieRingModule g E] [LieModule ℂ g E]

/-- A map equivariant for the positive nilpotent algebra is a weight
vector if its value at a cyclic weight vector has the correct weight. -/
theorem weight_of_cyclic
    (h n : LieSubalgebra ℂ g) (κ ν : Module.Dual ℂ h) (φ₀ : M)
    (hgen : LieSubmodule.lieSpan ℂ n {φ₀} = ⊤)
    (hnorm : ∀ H : h, ∀ X ∈ n, ⁅(H : g), X⁆ ∈ n)
    (f : M →ₗ[ℂ] E)
    (hn : ∀ X ∈ n, ∀ φ, ⁅X, f φ⁆ = f ⁅X, φ⁆)
    (hκ : ∀ H : h, ⁅(H : g), φ₀⁆ = κ H • φ₀)
    (hν : ∀ H : h, ⁅(H : g), f φ₀⁆ = ν H • f φ₀) :
    ∀ H : h, ⁅(H : g), f⁆ = (ν - κ) H • f := by
  have hfN (X : g) (hX : X ∈ n) : ⁅X, f⁆ = 0 := by
    ext φ
    simp only [LieHom.lie_apply, hn X hX φ, sub_self, LinearMap.zero_apply]
  intro H
  let q : M →ₗ[ℂ] E := ⁅(H : g), f⁆ - (ν - κ) H • f
  have hq : ∀ X ∈ n, ⁅X, q⁆ = 0 := by
    intro X hX
    have hb : ⁅X, (H : g)⁆ ∈ n := by
      rw [← lie_skew]
      exact n.neg_mem (hnorm H X hX)
    change ⁅X, ⁅(H : g), f⁆ - (ν - κ) H • f⁆ = 0
    rw [lie_sub, lie_smul, leibniz_lie, hfN X hX, hfN _ hb]
    simp
  have hq₀ : q φ₀ = 0 := by
    simp only [q, LinearMap.sub_apply, LinearMap.smul_apply, LieHom.lie_apply,
      hκ, map_smul, hν, sub_smul, sub_self]
  have hz : q = 0 := covariant_map_zero_of_cyclic n φ₀ hgen q hq₀ hq
  exact sub_eq_zero.mp hz

/-- A commuting endomorphism annihilating the value of an equivariant
map at a cyclic vector annihilates its entire image. -/
theorem annihilates_of_cyclic (n : LieSubalgebra ℂ g) (φ₀ : M)
    (hgen : LieSubmodule.lieSpan ℂ n {φ₀} = ⊤)
    (f : M →ₗ[ℂ] E) (hn : ∀ X ∈ n, ∀ φ, ⁅X, f φ⁆ = f ⁅X, φ⁆)
    (B : Module.End ℂ E) (hc : ∀ X : g, ∀ y : E, B ⁅X,y⁆ = ⁅X,B y⁆)
    (hz : B (f φ₀) = 0) : ∀ φ, B (f φ) = 0 := by
  have h : B.comp f = 0 := by
    apply covariant_map_zero_of_cyclic n φ₀ hgen _ hz
    intro X hX
    ext φ
    simp only [LieHom.lie_apply,LinearMap.comp_apply,← hc,hn X hX,sub_self,LinearMap.zero_apply]
  exact fun φ ↦ LinearMap.congr_fun h φ

end SectionFive

end ClassicalFPP
