import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SiegelBlockEnumeration
import ClassicalFPP.SectionFiveCartanData

/-! Joint identification of the compact and split characters in Proposition 5.2. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
namespace ClassicalFPP.SectionFive.CartanData

variable {p q m r s : ℕ}

/-- For the ordinary coefficient on the quaternionic lines, μ is the
compact Harish-Chandra parameter and ν is the differential on positive
real scalars. The deviations are chosen nonnegative. -/
def ordinaryPairs (μ : Fin r → ℕ) (ν : Fin r → ℝ) : Multiset (ℝ × ℝ) :=
  Finset.univ.val.map fun i ↦ ((μ i : ℝ) / 2, |ν i| / 2)

/-- Agreement up to a permutation within equal contents suffices. -/
theorem eq_of_restored {c v v' : Fin p ⊕ Fin q → ℝ}
    {f g : CartanData} (hf : f.Rows c) (hg : g.Rows c)
    (sf : f.Spectrum c v) (sg : g.Spectrum c v')
    (σ : Equiv.Perm (Fin p ⊕ Fin q))
    (hc : ∀ i, c (σ i) = c i) (hv : ∀ i, v' (σ i) = v i) :
    f = g := by
  apply eq_of_cartan (hf.1.trans hg.1.symm) (hf.2.trans hg.2.symm)
  unfold Spectrum at sf sg
  rw [sf,sg]
  conv => rhs; rw [← Multiset.map_univ_val_equiv σ,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  simp only [Function.comp_apply,hc,hv]

/-- Matching *pairs* determines one common reindexing of both labels.
In particular, all copies with ν = 0 are retained. No parity condition on
a final limit parameter is imposed on this discrete inducing datum. -/
theorem ordinary_labels {c v v' : Fin p ⊕ Fin q → ℝ}
    {f g : CartanData} (hf : f.Rows c) (hg : g.Rows c)
    (sf : f.Spectrum c v) (sg : g.Spectrum c v')
    (σ : Equiv.Perm (Fin p ⊕ Fin q))
    (hc : ∀ i, c (σ i) = c i) (hv : ∀ i, v' (σ i) = v i)
    (k : Weight s) (x : Fin s → ℝ) (hl : f.Lines k m x)
    (μ : Fin r → ℕ) (ν : Fin r → ℝ) (hp : g.pairs = ordinaryPairs μ ν) :
    g.lower = 0 ∧ g.upper = fixedCoordinates m ∧
    ∃ e : Fin s ≃ Fin r, ∀ i, μ (e i) = k i + 1 ∧ |ν (e i)| = 2 * x i := by
  have eq := eq_of_restored hf hg sf sg σ hc hv
  rw [eq] at hl
  refine ⟨hl.1,hl.2.1,?_⟩
  obtain ⟨e,he⟩ := SiegelBlocks.match_multisets
    (fun i ↦ (((k i : ℝ) + 1) / 2,x i))
    (fun j ↦ ((μ j : ℝ) / 2,|ν j| / 2)) (hl.2.2.symm.trans hp)
  refine ⟨e,fun i ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he i)
  have hu : (μ (e i) : ℝ) = (k i : ℝ) + 1 := by linarith
  exact ⟨by exact_mod_cast hu,by linarith⟩

#print axioms ordinary_labels
end ClassicalFPP.SectionFive.CartanData
