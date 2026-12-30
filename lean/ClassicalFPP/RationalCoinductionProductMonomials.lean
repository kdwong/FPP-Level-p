import SharedGK.Modules.Basic
import ClassicalFPP.EnvelopingCoinducedGrading
import Mathlib.Algebra.Lie.Prod

/-! Ordered opposite monomials for a product Lie algebra. -/

noncomputable section

open LieAlgebra TauCeti.UniversalEnvelopingAlgebra

set_option autoImplicit false

namespace ClassicalFPP.EnvelopingCoinduction

variable {I J g h : Type*} [LinearOrder I] [LinearOrder J]
  [LinearOrder (I ⊕ J)] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The monomial indices of the two factors are equivalent to the
monomial indices on the union of the two ordered bases. -/
def productMonomialIndex (I J : Type*) [DecidableEq I] [DecidableEq J] :
    Multiset I × Multiset J ≃ Multiset (I ⊕ J) := by
  exact (Equiv.prodCongr Multiset.toFinsupp.toEquiv Multiset.toFinsupp.toEquiv).trans
    (Finsupp.sumFinsuppEquivProdFinsupp.symm.trans Multiset.toFinsupp.toEquiv.symm)

theorem productMonomialIndex_apply (a : Multiset I) (b : Multiset J) :
    productMonomialIndex I J (a, b) = a.map Sum.inl + b.map Sum.inr := by
  have h : Finsupp.sumFinsuppEquivProdFinsupp.symm (a.toFinsupp, b.toFinsupp) =
      a.toFinsupp.mapDomain (Sum.inl : I → I ⊕ J) + b.toFinsupp.mapDomain Sum.inr := by
    ext (i | j)
    · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.add_apply,
        Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range, add_zero]
      simp
    · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, Finsupp.add_apply,
        Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range, zero_add]
      simp
  change Finsupp.toMultiset (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.toFinsupp, b.toFinsupp)) = _
  rw [h, Finsupp.toMultiset_add,
    ← Finsupp.toMultiset_map a.toFinsupp (Sum.inl : I → I ⊕ J),
    ← Finsupp.toMultiset_map b.toFinsupp (Sum.inr : J → I ⊕ J),
    Multiset.toFinsupp_toMultiset, Multiset.toFinsupp_toMultiset]

local instance productIndexLE : LE (I ⊕ J) :=
  (inferInstance : LinearOrder (I ⊕ J)).toLE

local instance productIndexDecidableLE : DecidableLE (I ⊕ J) :=
  (inferInstance : LinearOrder (I ⊕ J)).toDecidableLE

/-- With the first block placed before the second, an ordered opposite
monomial of the product factors through the two enveloping inclusions.
The antipode reverses the order of the two blocks. -/
theorem product_opposite_monomial (e : I → g) (f : J → h)
    (hI : ∀ a b : I, Sum.inl a ≤ (Sum.inl b : I ⊕ J) ↔ a ≤ b)
    (hJ : ∀ a b : J, Sum.inr a ≤ (Sum.inr b : I ⊕ J) ↔ a ≤ b)
    (hIJ : ∀ a : I, ∀ b : J, Sum.inl a ≤ (Sum.inr b : I ⊕ J))
    (a : Multiset I) (b : Multiset J) :
    envelopingAntipode
        (pbwMonomial ℂ (g × h)
          (Sum.elim (fun i ↦ (e i, 0)) (fun j ↦ (0, f j)))
          ((a.map (Sum.inl : I → I ⊕ J) + b.map Sum.inr).sort (· ≤ ·))) =
      Umap (LieHom.inr ℂ g h)
          (envelopingAntipode (pbwMonomial ℂ h f (b.sort (· ≤ ·)))) *
        Umap (LieHom.inl ℂ g h)
          (envelopingAntipode (pbwMonomial ℂ g e (a.sort (· ≤ ·)))) := by
  let l : List (I ⊕ J) := (a.sort (· ≤ ·)).map Sum.inl
  let m : List (I ⊕ J) := (b.sort (· ≤ ·)).map Sum.inr
  have hl : l.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (a.pairwise_sort (· ≤ ·)).imp (fun {x y} hxy ↦ (hI x y).mpr hxy)
  have hm : m.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (b.pairwise_sort (· ≤ ·)).imp (fun {x y} hxy ↦ (hJ x y).mpr hxy)
  have hsorted : (l ++ m).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨hl, hm, ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact hIJ i j
  have hl' : (l : Multiset (I ⊕ J)) = a.map Sum.inl := by
    change ((a.sort (· ≤ ·) : Multiset I).map Sum.inl) = _
    rw [Multiset.sort_eq]
  have hm' : (m : Multiset (I ⊕ J)) = b.map Sum.inr := by
    change ((b.sort (· ≤ ·) : Multiset J).map Sum.inr) = _
    rw [Multiset.sort_eq]
  have hmerge : (a.map (Sum.inl : I → I ⊕ J) + b.map Sum.inr).sort (· ≤ ·) = l ++ m := by
    have hs : ((l ++ m : List (I ⊕ J)) : Multiset (I ⊕ J)) =
        a.map Sum.inl + b.map Sum.inr := by
      change (l : Multiset (I ⊕ J)) + (m : Multiset (I ⊕ J)) = _
      rw [hl', hm']
    rw [← hs, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hsorted
  rw [hmerge, pbwMonomial_append, envelopingAntipode_mul,
    ← envelopingAntipode_natural, ← envelopingAntipode_natural, map_pbwMonomial, map_pbwMonomial]
  simp only [l, m, pbwMonomial_def, List.map_map, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, LieHom.inl_apply, LieHom.inr_apply]

end ClassicalFPP.EnvelopingCoinduction
