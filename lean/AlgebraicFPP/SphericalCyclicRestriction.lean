import AlgebraicFPP.SphericalCyclic

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace SphericalInduction
variable (D : SphericalInduction R τ ν d)

variable {J : HC.{0} R.pair} {γ : PairConjugation P}
local notation "σ₀" => Equiv.refl (Fin (n+1))

/-- A compact embedding carrying a vector to the constant function
identifies the fixed line in its domain. -/
theorem fixed_line_of_embedding
    {C : HC.{0} R.pair} (j : C.obj ⟶ D.principal σ₀)
    (hj : Function.Injective (GK.linear j)) (u : C.obj.V)
    (hu : GK.linear j u = D.constant σ₀)
    (hK : ∀ k, (D.principal σ₀).compactAction k (D.constant σ₀) = D.constant σ₀)
    (hline : ∀ x : (D.principal σ₀).V,
      (∀ k, (D.principal σ₀).compactAction k x = x) → ∃ a : ℂ, x = a • D.constant σ₀) :
    (∀ k, C.obj.compactAction k u = u) ∧
      ∀ x, (∀ k, C.obj.compactAction k x = x) → ∃ a : ℂ, x = a • u := by
  constructor
  · intro k
    apply hj
    rw [GK.group,hu,hK]
  · intro x hx
    obtain ⟨a,ha⟩ := hline (GK.linear j x) (fun k ↦ by rw [← GK.group,hx])
    refine ⟨a,hj ?_⟩
    rw [map_smul,hu,ha]

/-- The pairing with the opposite induced representation descends to
the quotient form on the cyclic submodule, even if the quotient map
is given only on a submodule containing the constant function. -/
theorem restricted_cyclic_comparison
    (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    {C : HC.{0} R.pair} (j : C.obj ⟶ D.principal σ₀)
    (hj : Function.Injective (GK.linear j)) (u : C.obj.V)
    (hu : GK.linear j u = D.constant σ₀)
    (q : C ⟶ J)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (e : D.principal σ₀ ⟶ D.principal Fin.revPerm) (he : D.Reduced Fin.revPerm e)
    (B : D.Opposite)
    (hK : ∀ k, (D.principal σ₀).compactAction k (D.constant σ₀) = D.constant σ₀)
    (hline : ∀ x : (D.principal σ₀).V,
      (∀ k, (D.principal σ₀).compactAction k x = x) → ∃ a : ℂ, x = a • D.constant σ₀)
    (hf : ∀ k v, B (D.constant Fin.revPerm) ((D.principal σ₀).compactAction k v) =
        B (D.constant Fin.revPerm) v)
    (hB : ∀ (X : l) x y, B ((D.principal Fin.revPerm).lieAction X x) y =
      B x (-(D.principal σ₀).lieAction (γ.lie X) y))
    (h₀ : B (D.constant Fin.revPerm) (D.constant σ₀) =
      H.toForm (GK.linear q.hom u) (GK.linear q.hom u))
    (x : C.obj.V) (hx : x ∈ cyclicSpace C.obj.lieAction u) :
    ∀ y, B (GK.linear e (GK.linear j x)) (GK.linear j y) =
      H.toForm (GK.linear q.hom x) (GK.linear q.hom y) := by
  let a := C.obj.lieAction
  let b : C.obj.V →ₗ⋆[ℂ] C.obj.V →ₗ[ℂ] ℂ :=
    (B.comp ((GK.linear e).comp (GK.linear j))).compl₂ (GK.linear j)
  let f : C.obj.V →ₗ⋆[ℂ] C.obj.V →ₗ[ℂ] ℂ :=
    (H.toForm.comp (GK.linear q.hom)).compl₂ (GK.linear q.hom)
  have hb (X : l) (v w : C.obj.V) :
      b (a X v) w = b v (-a (γ.lie X) w) := by
    simp only [b,a,LinearMap.compl₂_apply,LinearMap.comp_apply,GK.lie,hB,map_neg]
  have hq (X : l) (v w : C.obj.V) :
      f (a X v) w = f v (-a (γ.lie X) w) := by
    simp only [f,a,LinearMap.compl₂_apply,LinearMap.comp_apply,map_neg,GK.lie]
    rw [← map_neg]
    exact H.lieInvariant X (GK.linear q.hom v) (GK.linear q.hom w)
  obtain ⟨hk,hl⟩ := D.fixed_line_of_embedding j hj u hu hK hline
  let f₀ := (B (D.constant Fin.revPerm)).comp (GK.linear j)
  have hf₀ (k : R.K) (v : C.obj.V) : f₀ (C.obj.compactAction k v) = f₀ v := by
    simp only [f₀,LinearMap.comp_apply,GK.group,hf]
  have ht (y) : b u y = (1 : ℂ) * f u y := by
    rw [one_mul]
    change B (GK.linear e (GK.linear j u)) (GK.linear j y) = _
    rw [hu,D.reduced_constant he]
    exact fixed_quotient_row R ha q H u hk hl f₀ hf₀
      (by simpa only [f₀,LinearMap.comp_apply,hu] using h₀) y
  intro y
  exact (proportional_on_cyclicSpace a γ.lie b f hb hq ht x hx y).trans (one_mul _)

end SphericalInduction
end SectionNine
end ClassicalFPP
