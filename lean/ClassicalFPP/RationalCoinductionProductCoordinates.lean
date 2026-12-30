import ClassicalFPP.RationalCoinductionProductMonomials
import ClassicalFPP.RationalCoinducedFiniteSupport
import Mathlib.LinearAlgebra.Basis.Prod

/-! Finite coordinates for rational coinduction on a product parabolic. -/

noncomputable section

open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open ClassicalFPP.EnvelopingCoinduction
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace ClassicalFPP.RationalCoinduction

universe u

variable {B g h I J : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [Finite I] [Finite J] [LinearOrder I] [LinearOrder J] [LinearOrder (I ⊕ J)]
  (p : LieSubalgebra ℂ (g × h)) {P : GKCoordinates B (g × h)} [P.Presentation] {Q : GKCoordinates B p} [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

private abbrev coinducedProductObject : Representations.{u} P := coinduced.{u,u,u} p Z hP

local notation "X" => coinducedProductObject p Z hP
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

local instance jointIndexLE : LE (I ⊕ J) :=
  (inferInstance : LinearOrder (I ⊕ J)).toLE

local instance jointIndexDecidableLE : DecidableLE (I ⊕ J) :=
  (inferInstance : LinearOrder (I ⊕ J)).toDecidableLE

/-- The evaluations of a graded rational coinduced module for the product
parabolic have finite support when indexed by pairs of opposite monomials.
The given complement basis is the juxtaposition of the bases of the
two opposite radicals. -/
theorem exists_product_opposite_monomial_evaluation
    {N : Submodule ℂ (g × h)} (hN : IsCompl N p.toSubmodule)
    (b : Module.Basis (I ⊕ J) ℂ N) (b₁ : I → g) (b₂ : J → h)
    (hbasis : (fun i ↦ (b i : g × h)) =
      Sum.elim (fun i ↦ (b₁ i, 0)) (fun j ↦ (0, b₂ j)))
    (hI : ∀ a b : I, Sum.inl a ≤ (Sum.inl b : I ⊕ J) ↔ a ≤ b)
    (hJ : ∀ a b : J, Sum.inr a ≤ (Sum.inr b : I ⊕ J) ↔ a ≤ b)
    (hIJ : ∀ a : I, ∀ b : J, Sum.inl a ≤ (Sum.inr b : I ⊕ J))
    (wt : I ⊕ J → ℂ) (T : p)
    (hb : ∀ j, ⁅(T : g × h), (b j : g × h)⁆ = wt j • (b j : g × h))
    (hwt : ∀ j, (wt j).re < 0)
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : P.inclusion t = (T : g × h))
    (s : ℂ) (hs : ∀ v, Z.action T v = s • v) :
    ∃ E : (X).V →ₗ[ℂ] (Multiset I × Multiset J →₀ Z.V), Function.Injective E ∧
      ∀ v a c, E v (a, c) = toEnveloping p Z hP v
        (Umap (LieHom.inr ℂ g h) (envelopingAntipode (pbwMonomial ℂ h b₂ (c.sort (· ≤ ·)))) *
          Umap (LieHom.inl ℂ g h) (envelopingAntipode (pbwMonomial ℂ g b₁ (a.sort (· ≤ ·))))) := by
  obtain ⟨F, hF, he⟩ := exists_opposite_monomial_evaluation p Z hP hN b wt T hb hwt t ht s hs
  let a := productMonomialIndex I J
  let l : (Multiset (I ⊕ J) →₀ Z.V) ≃ₗ[ℂ] (Multiset I × Multiset J →₀ Z.V) :=
    Finsupp.domLCongr a.symm
  refine ⟨l.toLinearMap.comp F, l.injective.comp hF, ?_⟩
  intro v m n
  change Finsupp.domCongr a.symm (F v) (m, n) = _
  change F v (a (m, n)) = _
  rw [he, hbasis]
  change toEnveloping p Z hP v (envelopingAntipode
    (pbwMonomial ℂ (g × h) (Sum.elim (fun i ↦ (b₁ i, 0)) (fun j ↦ (0, b₂ j)))
      ((productMonomialIndex I J (m, n)).sort (· ≤ ·)))) = _
  rw [productMonomialIndex_apply, product_opposite_monomial b₁ b₂ hI hJ hIJ]


section ProductComplement

variable (p₁ : LieSubalgebra ℂ g) (p₂ : LieSubalgebra ℂ h)
  {N₁ : Submodule ℂ g} {N₂ : Submodule ℂ h}

local notation "Qp" => (p₁.incl.prodMap p₂.incl).range

/-- The product parabolic has the product of the two opposite complements. -/
theorem isCompl_product_parabolic
    (h₁ : IsCompl N₁ p₁.toSubmodule) (h₂ : IsCompl N₂ p₂.toSubmodule) :
    IsCompl (N₁.prod N₂) (Qp).toSubmodule := by
  have he : (Qp).toSubmodule = p₁.toSubmodule.prod p₂.toSubmodule := by
    ext ⟨x, y⟩
    change (x, y) ∈ Qp ↔ x ∈ p₁ ∧ y ∈ p₂
    rw [LieHom.mem_range]
    constructor
    · rintro ⟨⟨v, w⟩, hvw⟩
      have hx : (v : g) = x := congrArg Prod.fst hvw
      have hy : (w : h) = y := congrArg Prod.snd hvw
      exact ⟨hx ▸ v.property, hy ▸ w.property⟩
    · rintro ⟨hx, hy⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  rw [he]
  constructor
  · rw [Submodule.disjoint_def]
    rintro ⟨x, y⟩ hxy hxy'
    exact Prod.ext ((Submodule.disjoint_def.mp h₁.disjoint) x hxy.1 hxy'.1)
      ((Submodule.disjoint_def.mp h₂.disjoint) y hxy.2 hxy'.2)
  · rw [codisjoint_iff_le_sup]
    rintro ⟨x, y⟩ _
    obtain ⟨a, b, ha, hb, hab⟩ := Submodule.codisjoint_iff_exists_add_eq.mp h₁.codisjoint x
    obtain ⟨c, d, hc, hd, hcd⟩ := Submodule.codisjoint_iff_exists_add_eq.mp h₂.codisjoint y
    exact Submodule.mem_sup.mpr ⟨(a, c), ⟨ha, hc⟩, (b, d), ⟨hb, hd⟩, Prod.ext hab hcd⟩

private def productComplementEquiv (N₁ : Submodule ℂ g) (N₂ : Submodule ℂ h) :
    (N₁ × N₂) ≃ₗ[ℂ] N₁.prod N₂ where
  toFun x := ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  invFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The opposite basis of the product parabolic is obtained by inserting
the two opposite bases into the first and second factors. -/
theorem exists_product_complement_basis
    (b₁ : Module.Basis I ℂ N₁) (b₂ : Module.Basis J ℂ N₂) :
    ∃ b : Module.Basis (I ⊕ J) ℂ (N₁.prod N₂),
      (fun i ↦ (b i : g × h)) =
        Sum.elim (fun i ↦ ((b₁ i : g), 0)) (fun j ↦ (0, (b₂ j : h))) := by
  let b := (b₁.prod b₂).map (productComplementEquiv N₁ N₂)
  refine ⟨b, ?_⟩
  funext i
  dsimp only [b]
  rw [Module.Basis.map_apply]
  cases i with
  | inl i =>
    change (((b₁.prod b₂ (Sum.inl i)).1 : g), ((b₁.prod b₂ (Sum.inl i)).2 : h)) = _
    rw [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd]
    rfl
  | inr i =>
    change (((b₁.prod b₂ (Sum.inr i)).1 : g), ((b₁.prod b₂ (Sum.inr i)).2 : h)) = _
    rw [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd]
    rfl

end ProductComplement

end ClassicalFPP.RationalCoinduction
