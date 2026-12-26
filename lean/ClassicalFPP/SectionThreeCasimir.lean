import ClassicalFPP.CompactCasimirTransition
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel

noncomputable section

namespace ClassicalFPP.SectionThree

open scoped BigOperators

/-- The connection-Laplacian product rule used in Lemma 3.9, for an
orthonormal family of derivations and covariant derivatives. The first-order
Leibniz identities imply the second-order commutator identity. -/
theorem connection_laplacian_product_rule
    {ι R V : Type*} [Fintype ι] [CommRing R] [AddCommGroup V] [Module R V]
    (D : ι → R → R) (nabla : ι → V → V)
    (hadd : ∀ i v w, nabla i (v + w) = nabla i v + nabla i w)
    (hLeibniz : ∀ i f v, nabla i (f • v) = D i f • v + f • nabla i v)
    (f : R) (v : V) :
    -(∑ i, nabla i (nabla i (f • v))) - f • (-(∑ i, nabla i (nabla i v))) =
      (-(∑ i, D i (D i f))) • v -
        ((∑ i, D i f • nabla i v) + ∑ i, D i f • nabla i v) := by
  have he (i : ι) : nabla i (nabla i (f • v)) =
      D i (D i f) • v + D i f • nabla i v +
        (D i f • nabla i v + f • nabla i (nabla i v)) := by
    rw [hLeibniz, hadd, hLeibniz, hLeibniz]
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
    neg_smul, smul_neg]
  abel

end ClassicalFPP.SectionThree
